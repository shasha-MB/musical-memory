# -*- coding: utf-8 -*-
"""
现实版宝可梦 · 单文件版（Python 标准库，零第三方依赖）

用法：
    python 宝可梦.py            # 默认 http://127.0.0.1:8000
    python 宝可梦.py 9000       # 指定端口

功能：拍照/选图 → AI 识别是否动物 → 自动抠图 → 生成图鉴卡 → 地图标记
      + 社区救助信息 + 宠物医院认证/定向认捐/救治/领养 全流程

数据：程序同目录下 data.json（数据库）、uploads/（图片）。
上传到 GitHub 时这两个都在 .gitignore 里，运行后会自己生成。
"""

import base64
import hashlib
import hmac
import json
import mimetypes
import os
import posixpath
import re
import secrets
import socket
import sys
import threading
import time
import uuid
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

APP_TITLE = "现实版宝可梦 · 城市精灵图鉴"
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_FILE = os.path.join(BASE_DIR, "data.json")
UPLOAD_DIR = os.path.join(BASE_DIR, "uploads")
ENGINE_DIR = os.path.join(BASE_DIR, "engine")
ADMIN_FILE = os.path.join(BASE_DIR, "admin.html")
MAX_BODY = 32 * 1024 * 1024          # 单次请求最大 32MB

# 本地隔离依赖目录（qrcode 等纯 Python 组件，不影响系统环境）
PYLIBS_DIR = os.path.join(BASE_DIR, ".workbuddy", "pylibs")
if os.path.isdir(PYLIBS_DIR) and PYLIBS_DIR not in sys.path:
    sys.path.insert(0, PYLIBS_DIR)

# 业务数据表（浏览器可读写，服务端会按身份做归属与权限校验）
BIZ_TABLES = ["pokedex", "hospitals", "fundraisers", "treatments",
              "reviews", "stray_reports", "donations",
              "posts", "post_likes", "post_comments", "post_reposts", "profiles",
              "audit_logs"]
# 审核记录只允许主机写入，成员只能读
HOST_ONLY_WRITE = {"audit_logs"}
# 身份地基表（只能由服务端内部处理，绝不通过 /api/query 暴露）
AUTH_TABLES = ["users", "invite_codes", "sessions"]
# 好友关系表：只由 /api/friends 专用端点读写，禁止浏览器通过 /api/query 直接操作
PRIVATE_TABLES = ["friendships"]
TABLES = BIZ_TABLES + AUTH_TABLES + PRIVATE_TABLES

# 「仅好友可见」作用域：动态 / 图鉴 / 个人资料（含动态下的赞、评、转）。
# 成员 select 这些表时，服务端按好友关系做行级裁剪：非好友内容不下发，只回公开摘要。
# 其余业务表（医院、救助信息、定向认捐、救治、评价、认捐、审核记录）是全员协作数据，保持互看。
VIS_TABLES = {"pokedex", "profiles", "posts",
              "post_likes", "post_comments", "post_reposts"}
POST_INTERACT_TABLES = {"post_likes", "post_comments", "post_reposts"}
# profiles 的公开字段：主页封面（cover）对所有人可见。
# 非好友的 profile 行不整行丢弃，只回这份白名单（不含 id，避免被当成完整资料写回）；
# bio 等私密字段一律不下发。
PROFILE_PUBLIC_FIELDS = ("owner_id", "name", "avatar", "cover")

SESSION_DAYS = 30
PIN_MIN, PIN_MAX = 4, 8
FRIEND_NO_LEN = 8

DB_LOCK = threading.Lock()
SEED_LOCK = threading.Lock()

# ============================================================ 数据库


def _blank():
    return {"rows": {t: [] for t in TABLES}, "seq": {t: 0 for t in TABLES}}


def load_db():
    if not os.path.exists(DATA_FILE):
        return _blank()
    try:
        with open(DATA_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
    except Exception:
        return _blank()
    rows = d.get("rows") or {}
    seq = d.get("seq") or {}
    for t in TABLES:
        rows.setdefault(t, [])
        seq.setdefault(t, len(rows[t]))
    return {"rows": rows, "seq": seq}


def save_db(db):
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(db, f, ensure_ascii=False)
    os.replace(tmp, DATA_FILE)


def _as_int(v):
    try:
        return int(v)
    except Exception:
        return None


def _match(row, col, val):
    cur = row.get(col)
    iv, ic = _as_int(val), _as_int(cur)
    if iv is not None and ic is not None:
        return iv == ic
    return str(cur) == str(val)


def _key(v):
    if isinstance(v, bool):
        return int(v)
    if isinstance(v, (int, float)):
        return v
    return str(v or "")


def _now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


# ============================================================ 身份 / 分享码 / 会话
# 设计要点：
#   users       账号（id / name / pin_hash / role / status / avatar / bio）
#   invite_codes 分享码（code / max_uses / uses / active）
#   sessions    登录令牌（token / user_id / expires_at）
# 这三张表只在服务端内部使用，浏览器无法通过 /api/query 读写。

LOGIN_FAILS = {}
LOGIN_LOCK = threading.Lock()
CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"


def _hash_pin(pin, salt=None):
    salt = salt or secrets.token_hex(8)
    h = hashlib.pbkdf2_hmac("sha256", str(pin).encode("utf-8"), salt.encode("utf-8"), 120000).hex()
    return "pbkdf2$%s$%s" % (salt, h)


def _pin_ok(pin, stored):
    try:
        algo, salt, digest = str(stored).split("$")
    except Exception:
        return False
    if algo != "pbkdf2":
        return False
    calc = _hash_pin(pin, salt).split("$")[2]
    return hmac.compare_digest(calc, digest)


def _new_uid():
    return "u_" + secrets.token_hex(6)


def _new_token():
    return secrets.token_urlsafe(32)


def _gen_code(db):
    for _ in range(50):
        code = "PK-" + "".join(secrets.choice(CODE_ALPHABET) for _ in range(4))
        if not any(c.get("code") == code for c in db["rows"].get("invite_codes") or []):
            return code
    return "PK-" + secrets.token_hex(3).upper()


# ---------- 好友编号 ----------
# 8 位纯数字，注册时生成一次，终身不变、公开可见，用于精确查找好友。
# 昵称可能重复、也可能被修改，因此编号才是好友系统的稳定锚点。
def _gen_friend_no(db):
    users = db["rows"].get("users") or []
    used = {str(u.get("friend_no") or "") for u in users}
    for _ in range(200):
        no = str(secrets.randbelow(9) + 1) + "".join(
            str(secrets.randbelow(10)) for _ in range(FRIEND_NO_LEN - 1))
        if no not in used:
            return no
    # 极低概率的兜底：用时间戳后 8 位
    return str(int(time.time() * 1000))[-FRIEND_NO_LEN:]


def _ensure_friend_nos(db):
    """给历史账号补齐编号（升级旧数据时用），返回是否有改动。"""
    changed = False
    for u in db["rows"].get("users") or []:
        if not u.get("friend_no"):
            u["friend_no"] = _gen_friend_no(db)
            changed = True
    return changed


def friend_public(u):
    """好友系统对外暴露的用户信息：绝不包含 pin_hash / token 等敏感字段。"""
    if not u:
        return None
    return {"id": u.get("id"), "name": u.get("name"),
            "avatar": u.get("avatar") or "🐦", "bio": u.get("bio") or "",
            "friend_no": u.get("friend_no") or "",
            "role": u.get("role") or "member"}


def user_public(u):
    if not u:
        return None
    return {"id": u.get("id"), "name": u.get("name"), "avatar": u.get("avatar") or "🐦",
            "cover": u.get("cover") or "",
            "bio": u.get("bio") or "", "role": u.get("role") or "member",
            "status": u.get("status") or "active",
            "friend_no": u.get("friend_no") or "",
            "created_at": u.get("created_at"), "last_login": u.get("last_login")}


def _norm_name(name):
    return re.sub(r"\s+", " ", str(name or "")).strip()


def _find_user_by_name(rows, name):
    low = _norm_name(name).lower()
    for u in rows:
        if str(u.get("name") or "").strip().lower() == low:
            return u
    return None


def _active_invite(db):
    for c in db["rows"].get("invite_codes") or []:
        if c.get("active") and (not c.get("max_uses") or int(c.get("uses") or 0) < int(c.get("max_uses"))):
            return c
    return None


def _find_session(db, token):
    if not token:
        return None
    now = time.time()
    for s in db["rows"].get("sessions") or []:
        if s.get("token") == token:
            if float(s.get("expires_at") or 0) < now:
                return None
            return s
    return None


def auth_user(token):
    """令牌 → 用户（只读，不加锁，由调用方保证）"""
    if not token:
        return None
    with DB_LOCK:
        db = load_db()
        s = _find_session(db, token)
        if not s:
            return None
        for u in db["rows"].get("users") or []:
            if u.get("id") == s.get("user_id"):
                if (u.get("status") or "active") != "active":
                    return None
                return u
    return None


def _new_session(db, user):
    token = _new_token()
    now = time.time()
    db["rows"].setdefault("sessions", []).append({
        "id": _new_uid(), "token": token, "user_id": user["id"],
        "created_at": _now(), "expires_at": now + SESSION_DAYS * 86400,
    })
    # 顺手清理过期会话
    db["rows"]["sessions"] = [s for s in db["rows"]["sessions"]
                              if float(s.get("expires_at") or 0) >= now]
    return token


def _drop_sessions(db, uid, keep=None):
    db["rows"]["sessions"] = [s for s in db["rows"].get("sessions") or []
                              if s.get("user_id") != uid or (keep and s.get("token") == keep)]


def _ensure_profile(db, user):
    rows = db["rows"].setdefault("profiles", [])
    for p in rows:
        if str(p.get("owner_id")) == str(user["id"]):
            return p
    db["seq"]["profiles"] = int(db["seq"].get("profiles", 0)) + 1
    p = {"id": db["seq"]["profiles"], "owner_id": user["id"],
         "name": user.get("name"), "avatar": user.get("avatar") or "🐦",
         "bio": user.get("bio") or "", "created_at": _now()}
    rows.append(p)
    return p


def host_exists():
    with DB_LOCK:
        db = load_db()
    return any((u.get("role") == "host") for u in db["rows"].get("users") or [])


# ---------- /api/query 的权限规则 ----------

def auth_status(token=None):
    with DB_LOCK:
        db = load_db()
        users = db["rows"].get("users") or []
        setup = not any((u.get("role") == "host") for u in users)
        me = None
        if token:
            s = _find_session(db, token)
            if s:
                me = next((u for u in users if u.get("id") == s.get("user_id")), None)
                if me and (me.get("status") or "active") != "active":
                    me = None
        # 兼容旧数据：给升级前注册、还没有编号的账号补一个
        if _ensure_friend_nos(db):
            save_db(db)
        return {
            "setup": setup,
            "members": len([u for u in users if u.get("role") != "host"]),
            "user": user_public(me),
        }


def _clean_pin(pin):
    pin = str(pin or "").strip()
    if not pin.isdigit() or not (PIN_MIN <= len(pin) <= PIN_MAX):
        raise ValueError("PIN 必须是 %d-%d 位数字" % (PIN_MIN, PIN_MAX))
    return pin


def _clean_name(name):
    name = _norm_name(name)
    if not name:
        raise ValueError("请填写昵称")
    if len(name) > 12:
        raise ValueError("昵称最长 12 个字")
    return name


def auth_setup(name, pin):
    """首次初始化主机账号，并把旧的单人数据过继给主机"""
    name = _clean_name(name)
    pin = _clean_pin(pin)
    with DB_LOCK:
        db = load_db()
        users = db["rows"].setdefault("users", [])
        if any((u.get("role") == "host") for u in users):
            raise ValueError("主机账号已存在，请直接登录")
        user = {"id": _new_uid(), "name": name, "pin_hash": _hash_pin(pin),
                "friend_no": _gen_friend_no(db),
                "avatar": "🐦", "bio": "", "role": "host", "status": "active",
                "created_at": _now(), "last_login": _now()}
        users.append(user)
        # 旧数据全部过继给主机（原来写死 owner_id='trial-trainer'）
        for t in BIZ_TABLES:
            for r in db["rows"].get(t) or []:
                if str(r.get("owner_id")) in ("trial-trainer", "guest", "None"):
                    r["owner_id"] = user["id"]
        code = _gen_code(db)
        db["rows"].setdefault("invite_codes", []).append({
            "id": _new_uid(), "code": code, "max_uses": 0, "uses": 0,
            "active": True, "created_at": _now(), "created_by": user["id"]})
        _ensure_profile(db, user)
        token = _new_session(db, user)
        save_db(db)
    return {"token": token, "user": user_public(user), "invite": code}


# 头像 / 背景图：预设 emoji，或从相册上传后得到的 /uploads/ 图片路径。
# 服务端统一校验，避免有人直接调接口塞超长 / 异常字符串污染 data.json。
AVATAR_EMOJI = ("🐦", "🐱", "🐶", "🦊", "🐼", "🐹", "🐰", "🦉",
                "🐢", "🦌", "🐧", "🐸", "🐳", "🦔", "🐨", "🐻")


def _clean_media_path(v, folder):
    """只允许本服务 uploads/<folder>/ 下的图片路径；folder + 文件名均不含路径穿越。"""
    s = str(v or "").strip()
    if len(s) > 200 or not s.startswith("/uploads/%s/" % folder):
        return None
    if not re.fullmatch(r"/uploads/[A-Za-z0-9_\-]+/[A-Za-z0-9_\-]+\.(jpg|jpeg|png|webp|gif)",
                        s, re.I):
        return None
    return s


def _clean_avatar(v):
    s = str(v or "").strip()
    if s in AVATAR_EMOJI:
        return s
    return _clean_media_path(s, "avatars") or "🐦"


def _clean_cover(v):
    """背景图：合法路径原样返回；空值 / 非法值返回空串（= 用默认渐变背景）。"""
    return _clean_media_path(v, "covers") or ""


def auth_register(name, pin, code, avatar=None):
    name = _clean_name(name)
    pin = _clean_pin(pin)
    code = str(code or "").strip().upper()
    if not code:
        raise ValueError("请填写分享码")
    with DB_LOCK:
        db = load_db()
        users = db["rows"].setdefault("users", [])
        if not any((u.get("role") == "host") for u in users):
            raise ValueError("主机还没初始化好，请让主机先完成初始化")
        inv = None
        for c in db["rows"].get("invite_codes") or []:
            if str(c.get("code") or "").upper() == code:
                inv = c
                break
        if (not inv) or (not inv.get("active")):
            raise ValueError("分享码无效，请向主机索取最新的分享码")
        if inv.get("max_uses") and int(inv.get("uses") or 0) >= int(inv.get("max_uses")):
            raise ValueError("这个分享码已经用完了，请向主机索取新的")
        if _find_user_by_name(users, name):
            raise ValueError("昵称已被占用，换一个吧")
        user = {"id": _new_uid(), "name": name, "pin_hash": _hash_pin(pin),
                "friend_no": _gen_friend_no(db),
                "avatar": _clean_avatar(avatar),
                "bio": "", "role": "member", "status": "active",
                "created_at": _now(), "last_login": _now()}
        users.append(user)
        inv["uses"] = int(inv.get("uses") or 0) + 1
        _ensure_profile(db, user)
        token = _new_session(db, user)
        save_db(db)
    return {"token": token, "user": user_public(user)}


def auth_login(name, pin):
    key = _norm_name(name).lower()
    with LOGIN_LOCK:
        rec = LOGIN_FAILS.get(key)
        if rec and rec[0] >= 8 and time.time() - rec[1] < 120:
            raise ValueError("尝试次数过多，请 2 分钟后再试")
    with DB_LOCK:
        db = load_db()
        users = db["rows"].get("users") or []
        u = _find_user_by_name(users, name)
        ok = bool(u) and _pin_ok(pin, u.get("pin_hash"))
        if ok and (u.get("status") or "active") != "active":
            raise ValueError("该账号已被主机停用，请联系主机")
        if not ok:
            with LOGIN_LOCK:
                rec = LOGIN_FAILS.get(key) or [0, 0]
                LOGIN_FAILS[key] = [rec[0] + 1, time.time()]
            raise ValueError("昵称或 PIN 不正确")
        with LOGIN_LOCK:
            LOGIN_FAILS.pop(key, None)
        u["last_login"] = _now()
        token = _new_session(db, u)
        save_db(db)
        return {"token": token, "user": user_public(u)}


def auth_login_token(token):
    with DB_LOCK:
        db = load_db()
        s = _find_session(db, token)
        if not s:
            return None
        for u in db["rows"].get("users") or []:
            if u.get("id") == s.get("user_id"):
                if (u.get("status") or "active") != "active":
                    return None
                return user_public(u)
    return None


def auth_logout(token):
    if not token:
        return
    with DB_LOCK:
        db = load_db()
        db["rows"]["sessions"] = [s for s in db["rows"].get("sessions") or []
                                  if s.get("token") != token]
        save_db(db)


def auth_update_profile(uid, name=None, avatar=None, bio=None, cover=None):
    with DB_LOCK:
        db = load_db()
        user = next((u for u in db["rows"].get("users") or [] if u.get("id") == uid), None)
        if not user:
            raise ValueError("账号不存在")
        if name is not None:
            name = _clean_name(name)
            other = _find_user_by_name(db["rows"]["users"], name)
            if other and other.get("id") != uid:
                raise ValueError("昵称已被占用，换一个吧")
            user["name"] = name
        if avatar is not None and avatar:
            user["avatar"] = _clean_avatar(avatar)
        if bio is not None:
            user["bio"] = str(bio)[:60]
        if cover is not None:
            user["cover"] = _clean_cover(cover)
        prof = _ensure_profile(db, user)
        prof.update({"name": user.get("name"), "avatar": user.get("avatar"),
                     "bio": user.get("bio") or "",
                     "cover": user.get("cover") or ""})
        save_db(db)
    return user_public(user)


def host_overview(host, port=None):
    with DB_LOCK:
        db = load_db()
        users = [u for u in db["rows"].get("users") or [] if u.get("role") != "host"]
        inv = _active_invite(db)
        all_codes = [{"code": c.get("code"), "uses": c.get("uses") or 0,
                      "max_uses": c.get("max_uses") or 0, "active": bool(c.get("active")),
                      "created_at": c.get("created_at")}
                     for c in db["rows"].get("invite_codes") or []]
        counts = {t: len(db["rows"].get(t) or []) for t in BIZ_TABLES}
    code = (inv or {}).get("code") or ""
    # 由服务端算出局域网加入链接：避免主机在 127.0.0.1 打开时复制到无效地址
    join_url = None
    if port:
        ip = local_ip()
        if ip:
            join_url = "http://%s:%d/" % (ip, port)
            if code:
                join_url += "?invite=" + code
    return {"invite": ({"code": inv.get("code"), "uses": inv.get("uses") or 0,
                        "max_uses": inv.get("max_uses") or 0} if inv else None),
            "join_url": join_url,
            "codes": sorted(all_codes, key=lambda c: c.get("created_at") or "", reverse=True),
            "members": [user_public(u) for u in sorted(users, key=lambda x: x.get("created_at") or "")],
            "counts": counts}


def host_invite_action(host, action, max_uses=None):
    with DB_LOCK:
        db = load_db()
        codes = db["rows"].setdefault("invite_codes", [])
        if action == "rotate":
            for c in codes:
                if c.get("active"):
                    c["active"] = False
            code = _gen_code(db)
            codes.append({"id": _new_uid(), "code": code,
                          "max_uses": int(max_uses or 0), "uses": 0,
                          "active": True, "created_at": _now(), "created_by": host["id"]})
            save_db(db)
            return {"ok": True, "code": code}
        if action == "disable":
            for c in codes:
                if c.get("active"):
                    c["active"] = False
            save_db(db)
            return {"ok": True, "code": None}
        raise ValueError("未知操作")


def host_user_action(host, uid, action, value=None):
    with DB_LOCK:
        db = load_db()
        user = next((u for u in db["rows"].get("users") or [] if u.get("id") == uid), None)
        if not user:
            raise ValueError("成员不存在")
        if user.get("id") == host.get("id"):
            raise ValueError("不能对自己执行这个操作")
        if action == "disable":
            user["status"] = "disabled"
            _drop_sessions(db, uid)
        elif action == "enable":
            user["status"] = "active"
        elif action == "reset_pin":
            user["pin_hash"] = _hash_pin(_clean_pin(value))
            _drop_sessions(db, uid)
        elif action == "remove":
            db["rows"]["users"] = [u for u in db["rows"]["users"] if u.get("id") != uid]
            # 顺带清理与TA有关的好友关系，避免留下悬空记录
            db["rows"]["friendships"] = [r for r in db["rows"].get("friendships") or []
                                         if str(r.get("from_id")) != str(uid)
                                         and str(r.get("to_id")) != str(uid)]
            _drop_sessions(db, uid)
        else:
            raise ValueError("未知操作")
        save_db(db)
    return {"ok": True}


# ============================================================ 好友系统
# friendships：id / from_id(申请人) / to_id(接收人) / status / note / created_at
# 只由 /api/friends 读写：服务端一律以登录态身份为准，绝不信任前端传来的用户 id。
# 关系状态：pending（待对方同意） / accepted（已是好友）。


def _friend_rows(db):
    return db["rows"].setdefault("friendships", [])


def _relation(db, me, other):
    """两人之间的一条关系（任意方向）；有 accepted 时优先返回它。"""
    hits = [r for r in _friend_rows(db)
            if {str(r.get("from_id")), str(r.get("to_id"))} == {str(me), str(other)}]
    if not hits:
        return None
    hits.sort(key=lambda r: (r.get("status") != "accepted", str(r.get("created_at") or "")))
    return hits[0]


def _relation_label(r, me):
    if not r:
        return "none"
    if r.get("status") == "accepted":
        return "friend"
    return "pending_out" if str(r.get("from_id")) == str(me) else "pending_in"


def _friend_view(db, r, me):
    """关系 → 前端视图（附带对方公开信息）。"""
    other_id = r.get("to_id") if str(r.get("from_id")) == str(me) else r.get("from_id")
    u = next((x for x in db["rows"].get("users") or []
              if str(x.get("id")) == str(other_id)), None)
    return {
        "id": r.get("id"), "status": r.get("status"),
        "direction": "out" if str(r.get("from_id")) == str(me) else "in",
        "note": r.get("note") or "", "created_at": r.get("created_at"),
        "updated_at": r.get("updated_at"),
        "relation": _relation_label(r, me),
        "user": friend_public(u) or {
            "id": other_id, "name": "已注销的用户", "avatar": "👻", "friend_no": ""},
    }


def friends_action(user, action, payload=None, port=None):
    """好友系统统一入口：search / list / add / handle / remove / me"""
    payload = payload or {}
    me = user["id"]
    action = str(action or "list")
    with DB_LOCK:
        db = load_db()
        # 兼容旧数据，顺手补编号
        if _ensure_friend_nos(db):
            save_db(db)
        users = db["rows"].get("users") or []
        rows = _friend_rows(db)
        now = _now()

        if action == "me":
            mine = next((u for u in users if str(u.get("id")) == str(me)), None)
            return {"user": friend_public(mine)}

        if action == "search":
            q = _norm_name(payload.get("q"))
            if not q:
                return {"results": []}
            raw = q.replace("#", "").replace(" ", "")
            low = q.lower()
            cand = [u for u in users
                    if (u.get("status") or "active") == "active"
                    and (str(u.get("friend_no") or "") == raw
                         or str(u.get("id") or "") == raw
                         or low in str(u.get("name") or "").lower())]
            # 精确匹配优先，其余按注册时间
            cand.sort(key=lambda u: (not (str(u.get("friend_no") or "") == raw
                                          or str(u.get("name") or "").lower() == low),
                                     str(u.get("created_at") or "")))
            out = []
            for u in cand[:20]:
                r = _relation(db, me, u["id"])
                out.append({"user": friend_public(u),
                            "relation": _relation_label(r, me),
                            "request_id": (r.get("id") if r else None)})
            return {"results": out}

        if action == "list":
            friends, incoming, outgoing = [], [], []
            for r in rows:
                if str(r.get("from_id")) != str(me) and str(r.get("to_id")) != str(me):
                    continue
                v = _friend_view(db, r, me)
                if r.get("status") == "accepted":
                    friends.append(v)
                elif str(r.get("from_id")) == str(me):
                    outgoing.append(v)
                else:
                    incoming.append(v)
            k = lambda v: str(v.get("created_at") or "")
            for arr in (friends, incoming, outgoing):
                arr.sort(key=k, reverse=True)
            mine = next((u for u in users if str(u.get("id")) == str(me)), None)
            # 由服务端算「加我链接」：避免主机在 127.0.0.1 打开时复制到无效地址
            share_url = None
            no = (mine or {}).get("friend_no") or ""
            if port and no:
                ip = local_ip()
                if ip:
                    share_url = "http://%s:%d/?add=%s" % (ip, port, no)
            return {"friends": friends, "incoming": incoming, "outgoing": outgoing,
                    "pending_count": len(incoming), "me": friend_public(mine),
                    "share_url": share_url}

        if action == "add":
            target = str(payload.get("to") or "").strip()
            if not target:
                raise ValueError("请填写对方的昵称或编号")
            raw = target.replace("#", "").replace(" ", "")
            low = _norm_name(target).lower()
            act_users = [u for u in users if (u.get("status") or "active") == "active"]
            # 优先精确：编号 / 用户 id / 昵称完全一致
            matches = [u for u in act_users
                       if str(u.get("friend_no") or "") == raw
                       or str(u.get("id") or "") == raw
                       or str(u.get("name") or "").strip().lower() == low]
            if not matches:
                matches = [u for u in act_users
                           if low and low in str(u.get("name") or "").lower()]
            if not matches:
                raise ValueError("没找到这个编号或昵称，请核对后再试")
            other = matches[0]
            oid = other["id"]
            if str(oid) == str(me):
                raise ValueError("不能添加自己为好友")
            if len(matches) > 1 and str(other.get("friend_no")) != raw:
                raise ValueError("同名用户不止一位，请用 8 位编号精确添加")
            rel = _relation(db, me, oid)
            if rel:
                lab = _relation_label(rel, me)
                if lab == "friend":
                    raise ValueError("你们已经是好友了")
                if lab == "pending_out":
                    raise ValueError("申请已发出，等对方同意就好")
                if lab == "pending_in":
                    # 对方先申请过 → 直接互加，省掉一次确认
                    rel["status"] = "accepted"
                    rel["updated_at"] = now
                    save_db(db)
                    return {"ok": True, "became_friends": True, "to": friend_public(other)}
            note = str(payload.get("note") or "").strip()[:40]
            db["seq"]["friendships"] = int(db["seq"].get("friendships", 0)) + 1
            rows.append({"id": db["seq"]["friendships"], "from_id": me, "to_id": oid,
                         "status": "pending", "note": note,
                         "created_at": now, "updated_at": now})
            save_db(db)
            return {"ok": True, "became_friends": False, "to": friend_public(other)}

        if action in ("handle", "remove"):
            rid = payload.get("id")
            r = next((x for x in rows if str(x.get("id")) == str(rid)), None)
            if not r:
                raise ValueError("这条申请不存在或已被处理")
            if str(r.get("from_id")) != str(me) and str(r.get("to_id")) != str(me):
                raise PermissionError("没有权限操作这条记录")
            if action == "handle":
                act = str(payload.get("value") or "").lower()
                if str(r.get("to_id")) != str(me):
                    raise PermissionError("只有接收人可以处理这条申请")
                if r.get("status") != "pending":
                    raise ValueError("这条申请已经处理过了")
                if act == "accept":
                    r["status"] = "accepted"
                    r["updated_at"] = now
                    save_db(db)
                    return {"ok": True, "accepted": True}
                if act == "reject":
                    db["rows"]["friendships"] = [x for x in rows if x is not r]
                    save_db(db)
                    return {"ok": True, "accepted": False}
                raise ValueError("未知的处理方式")
            # remove：删除好友或撤回申请
            if r.get("status") == "pending" and str(r.get("from_id")) != str(me):
                raise PermissionError("只能撤回自己发出的申请")
            db["rows"]["friendships"] = [x for x in rows if x is not r]
            save_db(db)
            return {"ok": True}

        raise ValueError("未知的好友操作：" + action)


# ============================================================ 仅好友可见（读取裁剪）
def _visible_owners(db, uid):
    """当前用户能看到谁的内容：自己 + 已互加的好友。"""
    me = str(uid)
    ids = {me}
    for r in _friend_rows(db):
        if r.get("status") != "accepted":
            continue
        a, b = str(r.get("from_id")), str(r.get("to_id"))
        if a == me:
            ids.add(b)
        elif b == me:
            ids.add(a)
    return ids


def _content_owner(table, row, posts_by_id):
    """一行的「内容归属」：赞/评/转跟随原动态作者，其余看 owner_id。"""
    if table in POST_INTERACT_TABLES:
        p = posts_by_id.get(str(row.get("post_id")))
        if p is not None:
            return str(p.get("owner_id") or "")
    for k in ("owner_id", "author_id", "user_id", "created_by"):
        if row.get(k) is not None:
            return str(row[k])
    return ""


def _hidden_summary(db, owners):
    """被折叠内容的公开摘要：只有昵称/头像/编号/条数，绝不下发正文、图片、简介。"""
    by = {}
    for oid in owners:
        by.setdefault(str(oid), {"owner_id": str(oid), "count": 0})["count"] += 1
    users = db["rows"].get("users") or []
    for oid, e in by.items():
        u = next((x for x in users if str(x.get("id")) == oid), None) or {}
        e["name"] = u.get("name") or "训练家"
        e["avatar"] = u.get("avatar") or "🐦"
        e["friend_no"] = u.get("friend_no") or ""
    return {"count": len(owners),
            "people": sorted(by.values(), key=lambda e: -e["count"])[:8]}


def _can_write(table, row, uid, is_host, patch=None):
    """成员只能改/删属于自己的数据；主机不受限。"""
    if is_host:
        return True
    for k in ("owner_id", "captured_by", "created_by", "author_id", "user_id"):
        if row.get(k) is not None and str(row.get(k)) == str(uid):
            return True
    # 医院抢单：把 open 状态的救助信息认领给自己
    if table == "stray_reports" and patch and str(patch.get("captured_by")) == str(uid):
        if str(row.get("status") or "open") == "open":
            return True
    return False


def run_query(q, user=None):
    table = q.get("table")
    if table in AUTH_TABLES:
        raise ValueError("该数据表只由服务端管理，不能直接访问")
    if table in PRIVATE_TABLES:
        raise ValueError("好友关系请通过好友页面操作，不能直接访问该数据表")
    if table not in TABLES:
        raise ValueError("未知的数据表：" + str(table))
    op = q.get("op") or "select"
    filters = q.get("filters") or []
    mode = q.get("mode")
    payload = q.get("payload")
    order_by = q.get("orderBy")
    limit_n = q.get("limitN")
    with_count = bool(q.get("count"))

    if not user:
        raise PermissionError("未登录或登录已失效，请重新登录")

    uid = user.get("id")
    is_host = (user.get("role") == "host")

    with DB_LOCK:
        db = load_db()
        rows = db["rows"].setdefault(table, [])

        if op == "select":
            # 先按查询条件缩小范围，再做可见性裁剪，保证「公开摘要」只统计
            # 本次查询命中的行（比如看某人主页时不会把别人的条数算进来）。
            src = [dict(r) for r in rows]
            for col, val in filters:
                src = [r for r in src if _match(r, col, val)]

            # 仅好友可见：成员读动态/图鉴/资料时，非好友的行根本不进结果集，
            # 服务端只回一份公开摘要。主机不受限；写操作完全不受影响。
            vis = (not is_host) and (table in VIS_TABLES)
            hidden_owners = []
            if vis:
                visible = _visible_owners(db, uid)
                # 只有真实启用账号才值得提示「去加好友」；示例数据/已注销/已停用
                # 作者的内容既不返回、也不进摘要，避免出现加不了的人。
                real_users = {str(u.get("id")) for u in (db["rows"].get("users") or [])
                              if (u.get("status") or "active") == "active"}
                posts_by_id = {str(p.get("id")): p
                               for p in (db["rows"].get("posts") or [])}
                out = []
                for r in src:
                    owner = _content_owner(table, r, posts_by_id)
                    if not owner or owner in visible:
                        out.append(r)
                    elif owner in real_users:
                        hidden_owners.append(owner)
                        if table == "profiles":
                            # 封面(cover)公开：非好友也能看到对方主页背景图。
                            # 只回公开字段白名单，bio/正文/图片等一律不下发；
                            # 仍计入 hidden_owners，主页锁定态与条数统计保持不变。
                            out.append({k: r[k] for k in PROFILE_PUBLIC_FIELDS
                                        if k in r})
            else:
                out = src

            if isinstance(order_by, dict) and order_by.get("col"):
                col = order_by["col"]
                asc = order_by.get("asc", True)
                out.sort(key=lambda r: (r.get(col) is None,
                                        _key(r.get(col))), reverse=not asc)
            total = len(out)
            if isinstance(limit_n, int) and limit_n >= 0:
                out = out[:limit_n]
            hidden = _hidden_summary(db, hidden_owners) if hidden_owners else None
            if mode == "single":
                if not out:
                    return {"data": None, "count": total, "hidden": hidden,
                            "error": "没有找到记录"}
                return {"data": out[0], "count": total, "hidden": hidden,
                        "error": None}
            if mode == "maybe":
                return {"data": out[0] if out else None, "count": total,
                        "hidden": hidden, "error": None}
            return {"data": out, "count": total, "hidden": hidden, "error": None}

        if op == "insert":
            if table in HOST_ONLY_WRITE and not is_host:
                raise PermissionError("只有主机可以写入该类记录")
            items = payload if isinstance(payload, list) else [payload]
            created = []
            now = _now()
            for it in items:
                it = dict(it or {})
                db["seq"][table] = int(db["seq"].get(table, 0)) + 1
                row = {"id": db["seq"][table]}
                row.update(it)
                row.setdefault("created_at", now)
                # 归属由服务端强制注入，浏览器传什么都不算
                row["owner_id"] = uid
                rows.append(row)
                created.append(dict(row))
            save_db(db)
            data = created if isinstance(payload, list) else created[0]
            return {"data": data, "error": None}

        if op == "update":
            if table in HOST_ONLY_WRITE and not is_host:
                raise PermissionError("只有主机可以修改该类记录")
            patch = payload or {}
            # 归属字段不允许被改写
            patch.pop("owner_id", None)
            hit, denied = [], 0
            for r in rows:
                if not all(_match(r, c, v) for c, v in filters):
                    continue
                if not _can_write(table, r, uid, is_host, patch):
                    denied += 1
                    continue
                r.update(patch)
                hit.append(dict(r))
            save_db(db)
            if denied and not hit:
                raise PermissionError("没有权限修改他人的数据")
            return {"data": hit, "error": None}

        if op == "delete":
            if table in HOST_ONLY_WRITE and not is_host:
                raise PermissionError("只有主机可以删除该类记录")
            keep, removed, denied = [], [], 0
            for r in rows:
                if not all(_match(r, c, v) for c, v in filters):
                    keep.append(r)
                    continue
                if not _can_write(table, r, uid, is_host):
                    denied += 1
                    keep.append(r)
                    continue
                removed.append(dict(r))
            db["rows"][table] = keep
            save_db(db)
            if denied and not removed:
                raise PermissionError("没有权限删除他人的数据")
            return {"data": removed, "error": None}

        raise ValueError("未知的操作：" + str(op))


# ============================================================ AI 识别（可选）
# 设置环境变量 DASHSCOPE_API_KEY（阿里云百炼 / 通义千问）即可开启自动识别是否为动物 + 主体定位。
# 不设置也能用：跳过识别，直接按整图抠图。

VISION_MODEL = os.environ.get("VISION_MODEL", "qwen-vl-max-latest")
DASHSCOPE_URL = "https://dashscope.aliyuncs.com/compatible-mode/v1/chat/completions"

PROMPT = (
    "判断这张照片的主体是不是真实的小动物（猫、狗、鸟、鱼、兔、鼠、蜥蜴等活体动物）。\n"
    "人、昆虫标本、玩具、玩偶、雕塑、插画、Logo、食物、风景、物品都不算动物。\n"
    "严格只输出 JSON，不要任何解释，不要写任何多余字段：\n"
    '{"is_animal":true或false,"bbox":[x,y,w,h]}\n'
    "bbox 是动物主体在原图中的位置，用 0-1 归一化，x/y 为左上角，w/h 为宽高。"
)


def ai_enabled():
    return bool(os.environ.get("DASHSCOPE_API_KEY") or os.environ.get("OPENAI_API_KEY"))


def models_payload():
    if not ai_enabled():
        return {"models": [], "ai": False,
                "hint": "未配置 AI。设置环境变量 DASHSCOPE_API_KEY 后重启即可自动识别。"}
    return {"models": [{"id": VISION_MODEL, "name": VISION_MODEL,
                        "supportsImages": True, "disabled": False}], "ai": True}


def ai_recognize(data_url):
    key = os.environ.get("DASHSCOPE_API_KEY") or os.environ.get("OPENAI_API_KEY")
    if not key:
        return {"ok": False, "reason": "no_ai"}
    body = {
        "model": VISION_MODEL,
        "response_format": {"type": "json_object"},
        "messages": [
            {"role": "system", "content": "你是严格的动物识别引擎，只判断照片主体是不是真实活体动物并给出主体位置，只输出JSON。"},
            {"role": "user", "content": [
                {"type": "text", "text": PROMPT},
                {"type": "image_url", "image_url": {"url": data_url}},
            ]},
        ],
    }
    req = urllib.request.Request(
        DASHSCOPE_URL,
        data=json.dumps(body).encode("utf-8"),
        headers={"Content-Type": "application/json",
                 "Authorization": "Bearer " + key},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=45) as r:
            resp = json.loads(r.read().decode("utf-8"))
    except Exception as e:                     # 网络/额度问题 → 降级为手动
        return {"ok": False, "reason": "error", "error": "AI 服务调用失败：%s" % e}
    text = ""
    try:
        text = resp["choices"][0]["message"]["content"]
        if isinstance(text, list):
            text = "".join(p.get("text", "") for p in text if isinstance(p, dict))
    except Exception:
        return {"ok": False, "reason": "bad_json"}
    text = re.sub(r"^```(?:json)?|```$", "", (text or "").strip(),
                  flags=re.M).strip()
    try:
        j = json.loads(text)
    except Exception:
        return {"ok": False, "reason": "bad_json"}
    if j.get("is_animal") is False:
        return {"ok": False, "reason": "not_animal"}
    return {"ok": True, "bbox": j.get("bbox"), "species": j.get("species")}


# ============================================================ 设置 & 高德


SETTINGS_FILE = os.path.join(BASE_DIR, "settings.json")


def load_settings():
    try:
        with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
            return json.load(f) or {}
    except Exception:
        return {}


def save_settings(d):
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump(d, f, ensure_ascii=False, indent=2)
    except Exception as e:
        print("保存设置失败：", e)


def amap_search(name, address):
    """服务器代理高德 POI 搜索，取商家评分（绕过浏览器跨域）"""
    key = load_settings().get("amap_key") or os.environ.get("AMAP_KEY")
    if not key:
        return {"error": "还没配置高德 Key"}
    if not name:
        return {"error": "医院名称不能为空"}

    def get(url):
        req = urllib.request.Request(url, headers={"User-Agent": "PokemonPals/1.0"})
        with urllib.request.urlopen(req, timeout=15) as r:
            return json.loads(r.read().decode("utf-8"))

    try:
        q = urllib.request.quote(name + " " + (address or ""))
        sr = get("https://restapi.amap.com/v3/place/text?keywords=%s&types=07200"
                 "&key=%s&offset=1&page=1" % (q, key))
        pois = sr.get("pois") or []
        if not pois:
            return {"error": "未在高德找到该医院，请确认名称与地址"}
        poi = pois[0]
        rating = (poi.get("biz_ext") or {}).get("rating")
        if not rating:
            dr = get("https://restapi.amap.com/v3/place/detail?id=%s&key=%s"
                     % (poi.get("id"), key))
            dpois = dr.get("pois") or []
            if dpois:
                rating = (dpois[0].get("biz_ext") or {}).get("rating")
        if not rating:
            return {"error": "该医院暂无高德评分"}
        return {"rating": str(rating), "poi": poi.get("name"), "address": poi.get("address")}
    except Exception as e:
        return {"error": "高德请求失败：%s" % e}


# ============================================================ 示例数据

SEED_POKEDEX = [
    # (名字, 稀有度, 元素标签, 备注, emoji, 纬度, 经度)
    ("橘子", "常见", "毛茸茸", "在小区花坛边遇到的橘猫，看见我就翻肚皮。", "🐱", 31.2304, 121.4737),
    ("旺财", "常见", "元气", "楼下便利店门口的小狗，尾巴摇得像螺旋桨。", "🐶", 31.2280, 121.4690),
    ("团子", "少见", "圆滚", "公园长椅下的白兔，耳朵上有一撮灰毛。", "🐰", 31.2350, 121.4800),
]


def seed_demo(db=None):
    """首次运行填充示例数据，让页面打开就有内容可看（只做一次）"""
    with SEED_LOCK:
        own = db is None
        if own:
            with DB_LOCK:
                d = load_db()
        else:
            d = db
        rows = d["rows"].setdefault("pokedex", [])
        if rows:
            return False
        now = int(time.time() * 1000)
        for i, (name, rar, el, note, emo, lat, lng) in enumerate(SEED_POKEDEX):
            d["seq"]["pokedex"] = int(d["seq"].get("pokedex", 0)) + 1
            rows.append({
                "id": d["seq"]["pokedex"],
                "owner_id": "trial-trainer",
                "name": name, "rarity": rar, "element": el,
                "description": note,
                "photo_path": "emoji:" + emo,
                "cutout_path": None, "card_path": None,
                "lat": lat, "lng": lng,
                "place": "示例地点",
                "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ",
                                            time.gmtime(time.time() - i * 3600)),
            })
        if own:
            with DB_LOCK:
                save_db(d)
        return True


def seed_feed(db=None):
    """动态广场示例数据：动态/点赞/评论/转发/个人资料（posts 为空时补一次）"""
    with SEED_LOCK:
        own = db is None
        if own:
            with DB_LOCK:
                d = load_db()
        else:
            d = db
        if d["rows"].setdefault("posts", []):
            return False
        now = int(time.time() * 1000)
        iso = lambda ms: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(ms / 1000))
        H = 3600000

        def add(table, row):
            d["seq"][table] = int(d["seq"].get(table, 0)) + 1
            row = dict(row, id=d["seq"][table])
            d["rows"].setdefault(table, []).append(row)
            return row["id"]

        prof = d["rows"].setdefault("profiles", [])
        if not prof:
            add("profiles", {"owner_id": "trial-trainer", "name": "训练家",
                             "avatar": "🐦", "bio": "城市小动物观察员 · 图鉴收集爱好者 🐾"})

        p1 = add("posts", {"owner_id": "trial-trainer", "author_name": "训练家", "author_avatar": "🐦",
                           "text": "下班路上在天桥下遇到一只超亲人的橘猫，蹭了我一裤腿的毛！当场收服进图鉴啦～",
                           "photos": ["emoji:🐱"], "pet_id": 1, "pet_name": "大橘队长",
                           "type": "post", "ref_post_id": None,
                           "created_at": iso(now - 2 * H)})
        p2 = add("posts", {"owner_id": "demo-user-1", "author_name": "训练家小鹿", "author_avatar": "🦌",
                           "text": "小区花坛来了一家三口刺猬！刺猬妈妈带着俩娃过马路，整条路的车都停下来等它们先走，太暖了 🦔",
                           "photos": ["emoji:🦔", "emoji:🌿"], "pet_id": None, "pet_name": None,
                           "type": "post", "ref_post_id": None,
                           "created_at": iso(now - 5 * H)})
        p3 = add("posts", {"owner_id": "demo-user-2", "author_name": "训练家阿黄", "author_avatar": "🐕",
                           "text": "清晨江边跑步偶遇白鹭捕鱼，站在栈道看了十分钟全程，比什么治愈视频都管用 ✨",
                           "photos": ["emoji:🦢", "emoji:🌅", "emoji:💧"], "pet_id": None, "pet_name": None,
                           "type": "post", "ref_post_id": None,
                           "created_at": iso(now - 9 * H)})
        add("posts", {"owner_id": "demo-user-1", "author_name": "训练家小鹿", "author_avatar": "🦌",
                      "text": "太可爱了！下次蹲点带我一个 🙋",
                      "photos": [], "pet_id": None, "pet_name": None,
                      "type": "repost", "ref_post_id": p1,
                      "created_at": iso(now - 1 * H)})
        for pid, owner, name, av in [
                (p1, "demo-user-1", "训练家小鹿", "🦌"), (p1, "demo-user-2", "训练家阿黄", "🐕"),
                (p2, "trial-trainer", "训练家", "🐦"), (p2, "demo-user-2", "训练家阿黄", "🐕"),
                (p3, "trial-trainer", "训练家", "🐦")]:
            add("post_likes", {"post_id": pid, "owner_id": owner, "liker_name": name, "liker_avatar": av})
        for pid, owner, name, av, txt in [
                (p1, "demo-user-1", "训练家小鹿", "🦌", "橘猫是不是就是图鉴里那只大橘队长！"),
                (p1, "demo-user-2", "训练家阿黄", "🐕", "裤腿上的毛就是收服凭证哈哈"),
                (p2, "trial-trainer", "训练家", "🐦", "排队让行的司机们也很棒 👍")]:
            add("post_comments", {"post_id": pid, "owner_id": owner, "commenter_name": name,
                                  "commenter_avatar": av, "content": txt})
        add("post_reposts", {"post_id": p1, "owner_id": "demo-user-1", "reposter_name": "训练家小鹿"})
        if own:
            with DB_LOCK:
                save_db(d)
        return True


# 内嵌示例数据前端脚本：封面用 emoji 直接画，不依赖任何图片文件
SEED_JS = r"""
const EMOJI_COVER = emo => 'data:image/svg+xml,'+encodeURIComponent(
  '<svg xmlns="http://www.w3.org/2000/svg" width="480" height="360">'+
  '<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1">'+
  '<stop offset="0" stop-color="#d9f0e2"/><stop offset="1" stop-color="#f4e6c8"/></linearGradient></defs>'+
  '<rect width="480" height="360" fill="url(#g)"/>'+
  '<circle cx="240" cy="176" r="128" fill="#ffffff" opacity="0.55"/>'+
  '<text x="240" y="250" font-size="160" text-anchor="middle">'+emo+'</text></svg>');

/* 示例数据的封面：photo_path 存 emoji:🐱 时，前端直接画一张渐变卡面 */
function coverSrc(path){
  if(!path) return PAW_PLACEHOLDER;
  if(path.indexOf('emoji:') === 0) return EMOJI_COVER(path.slice(6));
  return path;
}
"""


CSS = r"""

:root{
  --bg:#f8f9f8; --card:#ffffff; --ink:#2b332e; --sub:#8b938d; --line:#e6e9e5; --line2:#eef0ec;
  --green:#5b7f6b; --green-d:#476654; --orange:#b07d55; --red:#b25b5b; --gold:#a68a4a;
  --blue:#6b86a6; --purple:#8a7fa6; --teal:#6f9a94; --gray:#9aa39c;
  --wechat:#5b7f6b; --qq:#6b86a6;
  --r:10px; --shadow:0 1px 3px rgba(30,40,32,.06);
}
*{box-sizing:border-box; margin:0; padding:0; -webkit-tap-highlight-color:transparent}
html,body{height:100%}
body{font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif; background:#e8ece4; color:var(--ink); display:flex; justify-content:center;}
#phone{width:100%; max-width:520px; min-height:100vh; background:var(--bg); position:relative; display:flex; flex-direction:column; box-shadow:0 0 40px rgba(0,0,0,.12);}
header{position:sticky; top:0; z-index:50; background:linear-gradient(135deg,#3a9e6e,#2f7f58); color:#fff; padding:14px 16px; display:flex; align-items:center; gap:10px;}
header .logo{font-size:22px}
header h1{font-size:17px; font-weight:700; flex:1}
header .hd-btn{background:rgba(255,255,255,.18); border:none; color:#fff; padding:7px 12px; border-radius:999px; font-size:13px; cursor:pointer}
main{flex:1; padding:14px 14px 84px; }
.view{display:none} .view.active{display:block}
.tabbar{position:fixed; bottom:0; z-index:60; width:100%; max-width:520px; background:#fff; border-top:1px solid var(--line); display:flex; padding:6px 0 calc(6px + env(safe-area-inset-bottom));}
.tabbar button{flex:1; background:none; border:none; font-size:11px; color:var(--sub); cursor:pointer; padding:4px 0}
.tabbar button .ic{font-size:20px; display:block; line-height:24px}
.tabbar button.on{color:var(--green-d); font-weight:700}
.card{background:var(--card); border-radius:var(--r); box-shadow:var(--shadow); padding:14px; margin-bottom:12px}
.h-row{display:flex; align-items:center; gap:10px}
.h-title{font-size:16px; font-weight:700}
.sub{color:var(--sub); font-size:12px}
.btn{display:inline-flex; align-items:center; justify-content:center; gap:6px; border:none; border-radius:12px; padding:11px 16px; font-size:14px; font-weight:600; cursor:pointer; background:var(--green); color:#fff; width:100%;}
.btn.sec{background:#eef3ec; color:var(--ink)}
.btn.warn{background:var(--orange)} .btn.danger{background:var(--red)}
.btn.sm{padding:7px 12px; font-size:12px; width:auto; border-radius:10px}
.btn:disabled{opacity:.5; cursor:not-allowed}
input,textarea,select{width:100%; border:1.5px solid var(--line); border-radius:12px; padding:11px 12px; font-size:14px; background:#fbfcfa; color:var(--ink); font-family:inherit; outline:none;}
input:focus,textarea:focus,select:focus{border-color:var(--green)}
textarea{resize:vertical; min-height:70px}
label.fl{display:block; font-size:12px; color:var(--sub); margin:10px 0 5px; font-weight:600}
.grid2{display:grid; grid-template-columns:1fr 1fr; gap:10px}
.grid3{display:grid; grid-template-columns:repeat(3,1fr); gap:8px}
.badge{display:inline-block; font-size:11px; font-weight:700; padding:3px 9px; border-radius:999px; color:#fff}
.b-open{background:var(--red)} .b-captured{background:var(--blue)} .b-fundraising{background:var(--orange)}
.b-treating{background:var(--teal)} .b-adoptable{background:var(--purple)} .b-adopted{background:var(--green)} .b-released{background:var(--gray)}
.rarity{font-size:11px; font-weight:700; padding:3px 9px; border-radius:999px; color:#fff}
.r-common{background:var(--gray)} .r-rare{background:var(--blue)} .r-epic{background:var(--purple)} .r-legend{background:linear-gradient(90deg,#f59e0b,#ef4444)}
.el-tag{font-size:11px; padding:3px 9px; border-radius:6px; background:#eef3ec; color:var(--green-d); font-weight:700}
.dex-grid{display:grid; grid-template-columns:1fr 1fr; gap:12px}
.dex-card{background:#fff; border-radius:var(--r); box-shadow:var(--shadow); overflow:visible; cursor:pointer}
.dex-card .ph{position:relative; height:120px; display:flex; align-items:flex-end; justify-content:center; font-size:44px}
.dex-card .ph::before{content:''; position:absolute; inset:0; border-radius:var(--r) var(--r) 0 0; background:linear-gradient(135deg,#dff0e4,#f5efe0)}
.dex-card .ph img.cover{position:relative; z-index:1; width:100%; height:120px; object-fit:cover; border-radius:var(--r) var(--r) 0 0}
.dex-card .ph img.cover.cf{object-position:top center}
.dex-card .ph img.pop{position:relative; z-index:2; max-height:128px; max-width:80%; object-fit:contain; margin-bottom:8px; filter:drop-shadow(0 8px 12px rgba(90,50,10,.28))}
.dex-card .info{position:relative; z-index:1; background:#fff; padding:10px 12px}
/* 合成卡面图 */
.cardface-img{display:block; width:100%; border-radius:18px; box-shadow:0 10px 26px rgba(60,40,10,.18); cursor:zoom-in}
.dex-card .nm{font-weight:800; font-size:14px}
.dex-card .sp{font-size:11px; color:var(--sub); margin:2px 0 6px}
.stat-row{display:flex; align-items:center; gap:6px; font-size:10px; margin-top:3px}
.stat-row .lb{width:26px; color:var(--sub); font-weight:700}
.stat-row .bar{flex:1; height:6px; border-radius:3px; background:#eef1ea; overflow:hidden}
.stat-row .bar i{display:block; height:100%; border-radius:3px}
.fab{position:fixed; right:18px; bottom:96px; z-index:55; width:58px; height:58px; border-radius:50%; border:none; background:var(--orange); color:#fff; font-size:26px; box-shadow:0 8px 20px rgba(255,138,61,.45); cursor:pointer}
#mapTab{height:calc(100vh - 190px); min-height:380px; border-radius:var(--r); overflow:hidden; box-shadow:var(--shadow)}
.modal-mask{position:fixed; inset:0; z-index:100; background:rgba(15,25,15,.5); display:flex; align-items:flex-end; justify-content:center;}
.modal{background:#fff; width:100%; max-width:520px; max-height:92vh; overflow-y:auto; border-radius:20px 20px 0 0; padding:18px 16px calc(20px + env(safe-area-inset-bottom));}
.modal .grip{width:40px; height:4px; border-radius:2px; background:#dfe5db; margin:0 auto 14px}
.modal h3{font-size:17px; margin-bottom:4px}
.modal .x{float:right; background:none; border:none; font-size:20px; color:var(--sub); cursor:pointer}
.progress{height:10px; background:#eef1ea; border-radius:5px; overflow:hidden; margin:8px 0}
.progress i{display:block; height:100%; background:linear-gradient(90deg,var(--orange),#ffb35c); border-radius:5px}
.timeline{border-left:2px solid var(--line); margin:8px 0 0 6px; padding-left:14px}
.timeline .ti{margin-bottom:14px; position:relative}
.timeline .ti::before{content:''; position:absolute; left:-20px; top:4px; width:9px; height:9px; border-radius:50%; background:var(--green)}
.timeline .ti .tt{font-size:13px; font-weight:700}
.timeline .ti .td{font-size:12px; color:var(--sub); margin-top:2px; white-space:pre-wrap; word-break:break-all}
.timeline img,.timeline video{max-width:100%; border-radius:10px; margin-top:6px}
.stars{color:var(--gold); font-size:14px; letter-spacing:1px}
.toast{position:fixed; top:18%; left:50%; transform:translateX(-50%); z-index:200; background:rgba(20,30,20,.88); color:#fff; padding:11px 18px; border-radius:12px; font-size:14px; max-width:80%; text-align:center; animation:fadein .2s}
@keyframes fadein{from{opacity:0; transform:translate(-50%,-8px)}to{opacity:1; transform:translate(-50%,0)}}
.empty{text-align:center; color:var(--sub); font-size:13px; padding:36px 10px}
.empty .big{font-size:40px; display:block; margin-bottom:8px}
.seg{display:flex; background:#eef1ea; border-radius:12px; padding:4px; margin-bottom:12px}
.seg button{flex:1; border:none; background:none; padding:8px 4px; border-radius:9px; font-size:13px; color:var(--sub); cursor:pointer; font-weight:600}
.seg button.on{background:#fff; color:var(--ink); box-shadow:0 2px 6px rgba(0,0,0,.08)}
.count-box{background:#fffbe8; border:1.5px dashed #f2d478; border-radius:12px; padding:10px 12px; font-size:13px; margin:10px 0; color:#8a6d1a}
.scan-preview{width:100%; max-height:220px; object-fit:cover; border-radius:12px; background:#eef1ea}
.spin{display:inline-block; width:16px; height:16px; border:2px solid rgba(255,255,255,.4); border-top-color:#fff; border-radius:50%; animation:sp 1s linear infinite}
@keyframes sp{to{transform:rotate(360deg)}}
.loading{text-align:center; color:var(--sub); padding:30px; font-size:13px}
.pill-row{display:flex; gap:8px; overflow-x:auto; padding:2px 0 8px}
.pill{flex-shrink:0; border:1.5px solid var(--line); background:#fff; border-radius:999px; padding:6px 14px; font-size:12px; font-weight:600; color:var(--sub); cursor:pointer}
.pill.on{background:var(--green); border-color:var(--green); color:#fff}
.map-mini{height:200px; border-radius:12px; overflow:hidden; margin:10px 0}
.notice{background:#e8f3ec; border-radius:12px; padding:12px; font-size:13px; color:#2f5b43; margin-bottom:12px; line-height:1.6}
.notice-warn{background:#fff8e8; border:1.5px solid #f0d79a; border-radius:12px; padding:12px; font-size:12.5px; line-height:1.65; color:#7a5c14; margin-top:10px}
.avatar{width:34px; height:34px; border-radius:50%; background:#dff0e4; display:flex; align-items:center; justify-content:center; font-size:16px}
.li{display:flex; gap:10px; padding:10px 0; border-bottom:1px solid var(--line); align-items:flex-start}
.li:last-child{border-bottom:none}
.li .lbody{flex:1; min-width:0}
.li .ltop{display:flex; align-items:center; gap:6px; flex-wrap:wrap}
a.link{color:var(--blue); text-decoration:none; font-size:12px}
/* ---- 登录页 ---- */
.auth-hero{font-size:44px; text-align:center; margin-bottom:4px}
.lm{display:flex; align-items:center; justify-content:center; gap:8px; width:100%; padding:13px; border-radius:14px; font-size:15px; font-weight:700; border:none; cursor:pointer; margin-bottom:10px; font-family:inherit}
.lm .ic{font-size:18px}
.lm.wechat{background:var(--wechat); color:#fff; box-shadow:0 6px 16px rgba(7,193,96,.28)}
.lm.qq{background:var(--qq); color:#fff; box-shadow:0 6px 16px rgba(18,183,245,.28)}
.lm.phone{background:#eef3ec; color:var(--ink); border:1.5px solid var(--line)}
.divider{display:flex; align-items:center; gap:10px; color:var(--sub); font-size:11px; margin:14px 0 10px}
.divider::before,.divider::after{content:''; flex:1; height:1px; background:var(--line)}
.tiny{font-size:11px; color:var(--sub); text-align:center; margin-top:10px; line-height:1.6}
/* ---- 拍照 / 抠图 / 虚拟动物 ---- */
.pick-row{display:grid; grid-template-columns:1fr 1fr; gap:10px; margin-top:12px}
.pick{position:relative; display:flex; flex-direction:column; align-items:center; gap:6px; padding:16px 10px; border:1.5px dashed #cfe0d3; border-radius:16px; background:#f7fbf8; cursor:pointer; font-size:13px; font-weight:600; color:var(--ink)}
.pick:active{background:#eef7f0}
.pick input{position:absolute; width:1px; height:1px; opacity:0; pointer-events:none}
.pick .pi{font-size:24px}
.cutbox{position:relative; margin-top:12px; border-radius:16px; padding:10px; min-height:150px; display:flex; align-items:center; justify-content:center; border:1.5px solid var(--line);
  background:linear-gradient(45deg,#eef3ee 25%,transparent 25%) 0 0/16px 16px,
    linear-gradient(-45deg,#eef3ee 25%,transparent 25%) 0 8px/16px 16px,
    linear-gradient(45deg,transparent 75%,#eef3ee 75%) 8px -8px/16px 16px,
    linear-gradient(-45deg,transparent 75%,#eef3ee 75%) -8px 0/16px 16px, #fff}
.cutbox img{max-width:100%; max-height:230px; display:block}
.cutbox.checker{background-image:linear-gradient(45deg,#e9ece6 25%,transparent 25%),linear-gradient(-45deg,#e9ece6 25%,transparent 25%),linear-gradient(45deg,transparent 75%,#e9ece6 75%),linear-gradient(-45deg,transparent 75%,#e9ece6 75%);background-size:14px 14px;background-position:0 0,0 7px,7px -7px,-7px 0;background-color:#fff}
/* 卡面式抠图预览：原图铺底 + 主体浮层 */
.cutbox.petcard{padding:0; border:none; overflow:hidden; background:#f5b382}
.cutbox.petcard .mini-bg{position:absolute; inset:0; width:100%; height:100%; object-fit:cover}
.cutbox.petcard #scanCutImg{position:relative; z-index:1; max-height:210px; filter:drop-shadow(0 10px 16px rgba(60,35,5,.3))}
/* ---- 修图工作台 ---- */
.ed-mask{position:fixed; inset:0; z-index:150; background:#f4f6f2; display:flex; flex-direction:column}
.ed-head{display:flex; align-items:center; gap:10px; padding:10px 14px; border-bottom:1px solid var(--line); background:#fff}
.ed-head b{font-size:15px}
.ed-head .x2{margin-left:auto; background:none; border:none; font-size:20px; color:var(--sub); cursor:pointer; line-height:1}
.ed-stage{position:relative; flex:1; min-height:0; overflow:auto; display:flex; padding:10px;
  background:linear-gradient(45deg,#e9ece6 25%,transparent 25%) 0 0/14px 14px,
    linear-gradient(-45deg,#e9ece6 25%,transparent 25%) 0 7px/14px 14px,
    linear-gradient(45deg,transparent 75%,#e9ece6 75%) 7px -7px/14px 14px,
    linear-gradient(-45deg,transparent 75%,#e9ece6 75%) -7px 0/14px 14px, #fff}
.ed-stage canvas{display:block; margin:auto; touch-action:none; max-width:none; max-height:none; cursor:crosshair}
.ed-bar{background:#fff; border-top:1px solid var(--line); padding:10px 14px calc(12px + env(safe-area-inset-bottom))}
.ed-tools{display:flex; gap:6px; overflow-x:auto; padding-bottom:2px}
.ed-t{flex:none; border:1.5px solid var(--line); background:#fff; color:var(--ink); border-radius:999px; padding:7px 12px; font-size:12.5px; font-weight:700; font-family:inherit; cursor:pointer}
.ed-t.on{background:var(--green); border-color:var(--green); color:#fff}
.ed-chip{flex:none; font-size:12px; color:var(--sub); align-self:center; padding:0 4px; font-weight:700}
.ed-cursor{position:fixed; display:none; border:1.5px solid #fff; box-shadow:0 0 0 1.5px rgba(0,0,0,.55), inset 0 0 0 1.5px rgba(0,0,0,.3); border-radius:50%; pointer-events:none; z-index:300}
.ed-loading{position:absolute; inset:0; display:flex; align-items:center; justify-content:center; background:rgba(255,255,255,.8); font-size:13px; color:#4a5a48; font-weight:700; z-index:5}
/* 卡面：原图做背景 + 抠图主体“破框”浮在上面（宝可梦卡牌风） */
.pet-stage{position:relative; height:224px; border-radius:18px; margin:14px 0 12px; display:flex; align-items:flex-end; justify-content:center}
.pet-stage.pop{margin-top:48px}
.stage-bg{position:absolute; inset:0; border-radius:18px; overflow:hidden; background:radial-gradient(circle at 50% 28%, #ffecc7 0%, #ffd7a8 46%, #f5b382 100%); box-shadow:var(--shadow)}
.pet-stage .stage-photo{position:absolute; inset:0; width:100%; height:100%; object-fit:cover}
.pet-stage .stage-dim{position:absolute; inset:0; background:linear-gradient(180deg, rgba(255,248,230,.06), rgba(122,74,31,.20))}
.pet-stage img.cut-pop{position:relative; z-index:2; max-height:246px; max-width:88%; object-fit:contain; margin-bottom:10px; transform:translateY(-30px); filter:drop-shadow(0 14px 22px rgba(90,50,10,.32)); animation:petFloatPop 3.4s ease-in-out infinite; cursor:pointer}
.pet-stage img.cut-photo{position:relative; z-index:2; max-height:180px; max-width:82%; margin-bottom:16px; border-radius:14px; box-shadow:0 10px 18px rgba(90,50,10,.22); animation:petFloat 3.4s ease-in-out infinite; cursor:pointer}
.pet-stage .paw{position:relative; z-index:2; font-size:74px; margin-bottom:20px; cursor:pointer; animation:petFloat 3.4s ease-in-out infinite}
@keyframes petFloat{0%,100%{transform:translateY(0) rotate(-1deg)}50%{transform:translateY(-9px) rotate(1deg)}}
@keyframes petFloatPop{0%,100%{transform:translateY(-30px) rotate(-1deg)}50%{transform:translateY(-40px) rotate(1deg)}}
.pet-stage.bounce img{animation:petBounce .62s ease}
.pet-stage.bounce img.cut-pop{animation:petBouncePop .62s ease}
@keyframes petBounce{0%{transform:scale(1)}35%{transform:scale(1.1) translateY(-14px)}70%{transform:scale(.97)}100%{transform:scale(1)}}
@keyframes petBouncePop{0%{transform:translateY(-30px) scale(1)}35%{transform:translateY(-46px) scale(1.08)}70%{transform:translateY(-28px) scale(.97)}100%{transform:translateY(-30px) scale(1)}}
.pet-bubble{position:absolute; top:12px; left:50%; transform:translate(-50%,-8px) scale(.92); opacity:0; background:#fff; color:#3f4a3f; border-radius:14px; padding:7px 12px; font-size:13px; font-weight:700; box-shadow:0 6px 18px rgba(0,0,0,.12); transition:.22s; white-space:nowrap; max-width:90%; z-index:3}
.pet-bubble.on{opacity:1; transform:translate(-50%,0) scale(1)}
.heart{position:absolute; font-size:16px; animation:heartUp 1.1s ease-out forwards; pointer-events:none; z-index:4}
@keyframes heartUp{0%{opacity:1; transform:translateY(0) scale(.6)}100%{opacity:0; transform:translateY(-62px) scale(1.35)}}
.pet-acts{display:grid; grid-template-columns:repeat(3,1fr); gap:8px; margin:10px 0}
.pet-acts button{padding:10px 4px; border-radius:14px; border:1.5px solid var(--line); background:#fff; font-size:13px; font-weight:700; font-family:inherit; cursor:pointer; color:var(--ink)}
.pet-acts button:active{transform:scale(.97); background:#f4f9f5}
.pet-stat{display:flex; align-items:center; gap:8px; font-size:12px; margin-top:6px}
.pet-stat .lb{width:46px; color:var(--sub); flex:none}
.pet-stat .bar{flex:1; height:8px; border-radius:5px; background:#eef2ee; overflow:hidden}
.pet-stat .bar i{display:block; height:100%; border-radius:5px; transition:width .3s}
/* ---- 动态广场 ---- */
.composer{display:flex; align-items:center; gap:10px; background:#fff; border-radius:var(--r); box-shadow:var(--shadow); padding:12px 14px; margin-bottom:12px; cursor:pointer}
.composer .ph-text{flex:1; background:#f0f4ef; border-radius:999px; padding:9px 14px; font-size:13px; color:var(--sub)}
.feed-tabs{display:flex; gap:8px; margin-bottom:12px}
.feed-tabs button{border:1.5px solid var(--line); background:#fff; color:var(--sub); border-radius:999px; padding:6px 14px; font-size:12.5px; font-weight:700; cursor:pointer; font-family:inherit}
.feed-tabs button.on{background:var(--green); border-color:var(--green); color:#fff}
.post{background:#fff; border-radius:var(--r); box-shadow:var(--shadow); padding:14px; margin-bottom:12px}
.post .phead{display:flex; align-items:center; gap:10px; cursor:pointer}
.post .phead .pavatar{width:42px; height:42px; border-radius:50%; background:#dff0e4; display:flex; align-items:center; justify-content:center; font-size:20px; flex:none}
.post .phead .pname{font-size:14px; font-weight:700}
.post .phead .ptime{font-size:11px; color:var(--sub); margin-top:2px}
.post .pdel{margin-left:auto; background:none; border:none; color:var(--sub); font-size:16px; cursor:pointer; padding:4px}
.post .ptext{font-size:14px; line-height:1.7; margin:10px 0 4px; white-space:pre-wrap; word-break:break-all}
.pphotos{display:grid; gap:6px; margin:10px 0 4px; border-radius:14px; overflow:hidden}
.pphotos.g1{grid-template-columns:1fr}
.pphotos.g2{grid-template-columns:1fr 1fr}
.pphotos.g3{grid-template-columns:1fr 1fr 1fr}
.pphotos img{width:100%; height:110px; object-fit:cover; display:block; cursor:zoom-in; background:#f0f2ee}
.pphotos.g1 img{height:220px}
.post .pet-ref{display:flex; align-items:center; gap:10px; background:#f4f9f5; border:1px solid var(--line); border-radius:12px; padding:8px 12px; margin:10px 0 2px; cursor:pointer}
.post .pet-ref .em{font-size:26px}
.post .pet-ref b{font-size:13px}
.post .pet-ref .sub{margin-left:auto}
.pquoted{background:#f5f7f3; border-radius:12px; padding:10px 12px; margin:10px 0 2px; cursor:pointer}
.pquoted .qa{font-size:12px; font-weight:700; color:var(--green-d)}
.pquoted .qt{font-size:13px; margin-top:4px; line-height:1.6; color:var(--ink)}
.pquoted .qp{display:flex; gap:6px; margin-top:8px}
.pquoted .qp img{width:56px; height:56px; object-fit:cover; border-radius:8px; background:#e8ece6}
.pacts{display:flex; border-top:1px solid var(--line2); margin-top:10px; padding-top:6px}
.pacts button{flex:1; background:none; border:none; padding:8px 0; font-size:13px; color:var(--sub); cursor:pointer; font-family:inherit; display:flex; align-items:center; justify-content:center; gap:6px; border-radius:10px}
.pacts button:active{background:#f0f4ef}
.pacts button.on{color:var(--red); font-weight:700}
.pacts .pv{font-variant-numeric:tabular-nums}
.pcomments{border-top:1px solid var(--line2); margin-top:2px; padding-top:8px}
.pcomments .cm{display:flex; gap:8px; padding:6px 0; align-items:flex-start}
.pcomments .cm .cav{width:26px; height:26px; border-radius:50%; background:#dff0e4; display:flex; align-items:center; justify-content:center; font-size:13px; flex:none}
.pcomments .cm .cb{flex:1; min-width:0; font-size:13px; line-height:1.55}
.pcomments .cm .cn{font-weight:700; color:var(--green-d); font-size:12px; margin-right:6px}
.pcomments .cm .cx{background:none; border:none; color:#c0c6bf; font-size:12px; cursor:pointer; padding:2px 4px; flex:none}
.pcomments .cmore{font-size:12px; color:var(--blue); background:none; border:none; padding:4px 0; cursor:pointer; font-family:inherit}
.cbox{display:flex; gap:8px; margin-top:8px; align-items:center}
.cbox input{flex:1; padding:8px 12px; border-radius:999px; font-size:13px}
.cbox button{border:none; background:var(--green); color:#fff; border-radius:999px; padding:8px 14px; font-size:13px; font-weight:700; cursor:pointer; font-family:inherit}
/* ---- 个人主页 ---- */
.prof-hero{background:linear-gradient(135deg,#3a9e6e,#2f7f58); border-radius:var(--r); color:#fff; padding:20px 16px 16px; margin-bottom:12px; box-shadow:var(--shadow)}
.prof-hero .top{display:flex; align-items:center; gap:14px}
.prof-hero .bigav{width:64px; height:64px; border-radius:50%; background:rgba(255,255,255,.22); display:flex; align-items:center; justify-content:center; font-size:32px; flex:none; border:2px solid rgba(255,255,255,.5)}
.prof-hero .nm{font-size:18px; font-weight:800}
.prof-hero .bio{font-size:12.5px; opacity:.85; margin-top:4px; line-height:1.6}
.prof-hero .edit{margin-left:auto; background:rgba(255,255,255,.18); border:none; color:#fff; padding:7px 12px; border-radius:999px; font-size:12.5px; cursor:pointer; font-family:inherit}
.prof-stats{display:flex; margin-top:16px; background:rgba(255,255,255,.14); border-radius:14px; padding:10px 0}
.prof-stats div{flex:1; text-align:center; cursor:pointer}
.prof-stats div:active{opacity:.75}
.prof-stats b{display:block; font-size:17px; font-weight:800; font-variant-numeric:tabular-nums}
.prof-stats span{font-size:11px; opacity:.8}
.mypets{display:flex; gap:10px; overflow-x:auto; padding:4px 0 8px}
.mypets .mp{flex:none; width:76px; text-align:center; cursor:pointer}
.mypets .mp img{width:72px; height:72px; object-fit:contain; border-radius:16px; background:linear-gradient(135deg,#dff0e4,#f5efe0); border:1px solid var(--line)}
.mypets .mp .mn{font-size:11px; font-weight:700; margin-top:4px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.avpick{display:flex; gap:8px; flex-wrap:wrap; margin-top:6px}
.avpick button{width:42px; height:42px; border-radius:50%; border:2px solid var(--line); background:#f6f9f5; font-size:20px; cursor:pointer; font-family:inherit}
.avpick button.on{border-color:var(--green); background:#e6f4ec}
/* 相册头像：图片铺满圆形头像容器 */
.av-img{width:100%; height:100%; object-fit:cover; border-radius:50%; display:block}
.av-edit{display:flex; align-items:center; gap:14px; margin-top:6px}
.av-prev{width:64px; height:64px; border-radius:50%; background:#f6f9f5; border:2px solid var(--line); display:flex; align-items:center; justify-content:center; font-size:30px; flex:none; overflow:hidden}
.av-ops{flex:1; min-width:0; display:flex; flex-direction:column; gap:6px; align-items:flex-start}
.av-ops .btn{width:auto; margin:0; padding:8px 14px}
/* 个人主页背景图：图片铺满 hero，叠一层暗渐变保证白字可读 */
.prof-hero{position:relative; overflow:hidden}
.prof-hero .cover-img{position:absolute; inset:0; width:100%; height:100%; object-fit:cover; z-index:0; display:block}
.prof-hero.has-cover::after{content:''; position:absolute; inset:0; z-index:0; background:linear-gradient(180deg,rgba(10,30,20,.34),rgba(10,30,20,.62))}
.prof-hero.has-cover .nm, .prof-hero.has-cover .bio{text-shadow:0 1px 3px rgba(0,0,0,.45)}
.prof-hero .top, .prof-hero .prof-stats{position:relative; z-index:1}
.cv-edit{display:flex; align-items:center; gap:14px; margin-top:6px}
.cv-prev{width:116px; height:66px; border-radius:12px; overflow:hidden; flex:none; position:relative; box-sizing:border-box; padding:4px;
  background:linear-gradient(135deg,#3a9e6e,#2f7f58); display:flex; align-items:center; justify-content:center; color:#fff; font-size:11px; text-align:center}
.cv-prev .cv-img{width:100%; height:100%; object-fit:cover; display:block}
/* 灯箱 */
.lightbox{position:fixed; inset:0; z-index:200; background:rgba(10,14,10,.88); display:flex; align-items:center; justify-content:center; cursor:zoom-out}
.lightbox img{max-width:94vw; max-height:92vh; border-radius:8px}
/* ===== 登录 / 注册 / 主机管理 ===== */
#authGate{position:fixed; inset:0; z-index:400; display:none; align-items:center; justify-content:center;
  padding:20px; background:linear-gradient(160deg,#eaf3e8 0%,#f7f2e4 60%,#f2ece4 100%); overflow-y:auto}
#authGate.on{display:flex}
.auth-card{width:100%; max-width:390px; background:#fff; border-radius:22px; padding:24px 20px 20px;
  box-shadow:0 18px 50px rgba(34,48,31,.16); margin:auto}
.auth-hero{text-align:center; margin-bottom:16px}
.auth-hero .paw{font-size:40px; line-height:1}
.auth-hero h2{font-size:19px; margin:8px 0 4px; letter-spacing:.5px}
.auth-hero p{color:var(--sub); font-size:12.5px; line-height:1.6; margin:0}
.auth-tabs{display:flex; background:#f2f5f1; border-radius:12px; padding:3px; margin:14px 0 6px}
.auth-tabs button{flex:1; border:none; background:transparent; padding:8px 0; font-size:13px; font-weight:700;
  color:var(--sub); border-radius:10px; cursor:pointer; font-family:inherit}
.auth-tabs button.on{background:#fff; color:var(--ink); box-shadow:0 1px 4px rgba(0,0,0,.08)}
.auth-err{display:none; background:#fdeceb; color:#b3261e; border-radius:10px; padding:9px 11px;
  font-size:12.5px; line-height:1.5; margin-top:10px}
.auth-err.on{display:block}
.auth-tip{color:var(--hint,#9aa1ab); font-size:11.5px; line-height:1.6; margin-top:10px; text-align:center}
.code-badge{display:inline-block; background:#eef7f0; border:1px dashed #9ec7a8; color:#2f5b43;
  border-radius:8px; padding:3px 8px; font-weight:800; letter-spacing:1px; font-size:13px}
.host-row{display:flex; align-items:center; gap:10px; padding:10px 0; border-bottom:1px solid var(--line2,#eef0f2)}
.host-row:last-child{border-bottom:none}
.host-row .hav{font-size:20px; width:34px; height:34px; border-radius:50%; background:#f2f6f1;
  display:flex; align-items:center; justify-content:center; flex:none}
.host-row .hinfo{flex:1; min-width:0}
.host-row .hinfo b{display:block; font-size:13.5px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.host-row .hinfo span{font-size:11px; color:var(--sub)}
.badge{display:inline-block; font-size:10px; padding:1px 6px; border-radius:999px; background:#eef3ec; color:#4a6b52; margin-left:4px}
.badge.off{background:#f6e7e4; color:#a13b2c}
.share-big{text-align:center; background:#eef7f0; border:1px dashed #9ec7a8; border-radius:16px; padding:16px 12px}
.share-big .lbl{font-size:11px; color:#5d7a63; letter-spacing:2px}
.share-big .code{font-size:34px; font-weight:900; letter-spacing:6px; color:#22301f; margin:2px 0 6px}
.share-url{margin-top:10px; background:#f6f8f5; border:1px solid #dce7dd; border-radius:14px; padding:12px 12px 10px}
.share-url .lbl{font-size:11px; color:#5d7a63; letter-spacing:1px; font-weight:700}
.share-url .url{font-size:12.5px; font-weight:700; color:#22301f; word-break:break-all; line-height:1.6; margin:6px 0 4px; user-select:all}
.share-url .tip{font-size:11px; color:var(--sub); line-height:1.6}
.danger-zone{border:1px solid #f0d6d2; background:#fdf7f6; border-radius:14px; padding:12px}
/* ===== 好友系统 ===== */
.fr-entry{display:flex; align-items:center; gap:12px; cursor:pointer; margin-bottom:12px}
.fr-entry:active{opacity:.8}
.fr-entry .ic{width:42px; height:42px; border-radius:14px; background:#eef7f0; display:flex; align-items:center; justify-content:center; font-size:21px; flex:none}
.fr-entry .tx{flex:1; min-width:0}
.fr-entry .tx b{display:block; font-size:14px}
.fr-entry .tx span{font-size:11.5px; color:var(--sub)}
.fr-badge{display:inline-block; background:var(--orange,#ff8a3d); color:#fff; font-size:11px; font-weight:800; border-radius:999px; padding:2px 7px; min-width:18px; text-align:center}
.fr-me{background:#f6f8f5; border:1px dashed #cfe0d2; border-radius:14px; padding:10px 12px; margin-bottom:12px; display:flex; align-items:center; gap:10px}
.fr-me .no{font-size:19px; font-weight:900; letter-spacing:2px; color:#22301f; font-variant-numeric:tabular-nums}
.fr-seg{display:flex; gap:5px; background:#f2f5f1; border-radius:12px; padding:4px; margin:12px 0}
.fr-seg button{flex:1; border:none; background:transparent; padding:8px 3px; font-size:12.5px; font-weight:700; color:var(--sub); border-radius:9px; cursor:pointer; font-family:inherit}
.fr-seg button.on{background:#fff; color:var(--ink); box-shadow:0 1px 4px rgba(0,0,0,.08)}
.fr-search{display:flex; gap:8px; margin-bottom:8px}
.fr-search input{flex:1; min-width:0; border:1px solid var(--line); border-radius:10px; padding:10px 12px; font-size:13.5px; font-family:inherit; background:#fff; color:var(--ink); outline:none}
.fr-search input:focus{border-color:var(--green,#3a9e6e)}
.fr-search .btn{width:auto; flex:none; margin:0; padding:0 16px}
.fr-row{display:flex; align-items:center; gap:10px; padding:10px 0; border-bottom:1px solid var(--line2,#eef0f2); flex-wrap:wrap}
.fr-row:last-child{border-bottom:none}
.fr-row .av{width:42px; height:42px; border-radius:50%; background:#f0f5ee; display:flex; align-items:center; justify-content:center; font-size:21px; flex:none; cursor:pointer}
.fr-row .info{flex:1; min-width:0; cursor:pointer}
.fr-row .info b{display:block; font-size:13.5px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.fr-row .info .no{font-size:11px; color:var(--sub); font-variant-numeric:tabular-nums}
.fr-row .info .bio{font-size:11px; color:var(--hint,#9aa1ab); white-space:nowrap; overflow:hidden; text-overflow:ellipsis}
.fr-row .ops{display:flex; gap:6px; flex:none; align-items:center}
.fr-row .ops button{border:1px solid var(--line); background:#fff; color:var(--ink); border-radius:999px; padding:6px 11px; font-size:11.5px; font-weight:700; cursor:pointer; font-family:inherit; white-space:nowrap}
.fr-row .ops button.pri{background:var(--green,#3a9e6e); border-color:var(--green,#3a9e6e); color:#fff}
.fr-row .ops button.ghost{color:var(--sub)}
.fr-tag{font-size:11px; color:var(--sub); white-space:nowrap}
.fr-note{width:100%; font-size:11.5px; color:var(--sub); background:#f7f9f6; border-radius:8px; padding:6px 9px; line-height:1.5; margin:-2px 0 6px 52px}
.fr-empty{text-align:center; color:var(--sub); font-size:12.5px; padding:22px 8px; line-height:1.9}
/* 仅好友可见：服务端折叠内容后，前端只拿公开摘要做的引导卡 */
.vis-lock{display:flex; align-items:center; gap:11px; background:#f4f8f3; border:1px dashed #c8ddc9; border-radius:14px; padding:11px 12px; margin:10px 0 12px; cursor:pointer}
.vis-lock:hover{background:#eef6ed}
.vis-lock .ic{width:36px; height:36px; flex:none; border-radius:11px; background:#e3f0e4; display:flex; align-items:center; justify-content:center; font-size:18px}
.vis-lock .tx{flex:1; min-width:0}
.vis-lock .tx b{display:block; font-size:13px; color:var(--ink); margin-bottom:2px}
.vis-lock .tx span{display:block; font-size:11px; color:var(--sub); line-height:1.5}

/* ===== 简洁朴素画风：统一收敛渐变 / 阴影 / 圆角 / 装饰 =====
   只作用于常规界面 chrome。抠图卡面的构图与暖橙舞台、画布棋盘格、
   封面暗色遮罩、进度条内联色、JS 动态样式均保持原样。 */
/* 1) 渐变 → 实色 */
header,.prof-hero,.cv-prev{background:var(--green-d) !important; box-shadow:none !important}
body{background:#eceeec !important}
#phone{box-shadow:none !important}
#authGate{background:#f1f3f0 !important}
.dex-card .ph::before,.mypets .mp img{background:#f1f3f0 !important}
.r-legend{background:#8a7fa6 !important}
.progress i{background:var(--green) !important}
.lm.wechat,.lm.qq{box-shadow:none !important}
.fab{background:var(--green-d) !important; box-shadow:0 2px 8px rgba(30,40,32,.18) !important}

/* 2) 卡片扁平：细边框代替投影 */
.card,.composer,.post,.dex-card,#mapTab{border:1px solid var(--line) !important; box-shadow:none !important}
.modal{box-shadow:0 8px 30px rgba(30,40,32,.12) !important}
.auth-card{box-shadow:0 6px 20px rgba(30,40,32,.10) !important}
.cardface-img{box-shadow:none !important}
.seg button.on,.fr-seg button.on,.auth-tabs button.on{box-shadow:none !important; border:1px solid var(--line)}

/* 3) 收敛圆角 */
.btn,.card,.composer,.post,.dex-card,.seg,.prof-hero,.prof-stats,.auth-card,
input,textarea,select,.notice,.notice-warn,.count-box,.share-big,.share-url,
.fr-me,.fr-note,.vis-lock,.danger-zone,.pphotos,.pquoted,.post .pet-ref,.pick{
  border-radius:10px !important}
.modal{border-radius:14px 14px 0 0 !important}

/* 4) 彩色 / 虚线提示块 → 中性浅灰 + 细实线 */
.notice,.notice-warn,.count-box,.share-big,.share-url,.fr-me,.fr-note,
.vis-lock,.danger-zone,.code-badge,.post .pet-ref,.pquoted,.pick{
  background:#f5f7f4 !important; border:1px solid var(--line) !important; color:var(--ink) !important}
.vis-lock:hover{background:#eef2ec !important}
.notice-warn,.count-box,.danger-zone{color:#6b5b3a !important}
.share-big .lbl,.share-url .lbl{color:var(--sub) !important}
.code-badge{color:#476654 !important}

/* 5) 次要控件中性化 */
.avatar,.post .phead .pavatar,.pcomments .cm .cav,.fr-row .av,.fr-entry .ic,
.host-row .hav,.el-tag,.btn.sec,.composer .ph-text,.seg,.auth-tabs,.fr-seg{
  background:#f1f3f0 !important}
.badge,.rarity{font-weight:600}
.toast{background:rgba(43,51,46,.92) !important; border-radius:8px !important}

/* 6) 字重收敛 */
.prof-hero .nm,.dex-card .nm,.prof-stats b{font-weight:700 !important}
.share-big .code,.fr-me .no{font-weight:700 !important; letter-spacing:3px !important}
.auth-hero .paw{font-size:34px}

/* 7) 去掉常驻浮动动画；点击反馈（bounce / 飘心）保留 */
.pet-stage img.cut-photo,.pet-stage img.cut-pop,.pet-stage .paw{animation:none !important}
"""

BODY = r"""

<div id="phone">
  <header>
    <span class="logo">🐾</span>
    <h1>现实版宝可梦</h1>
    <button class="hd-btn" id="hdAuthBtn" onclick="authClick()">我的</button>
  </header>

  <main>
    <!-- 图鉴 -->
    <section class="view" id="view-pokedex">
      <div class="card" id="dexStats"></div>
      <div class="pill-row" id="dexFilter"></div>
      <div class="dex-grid" id="dexGrid"></div>
      <button class="fab" onclick="openScan()" title="扫描小动物">📷</button>
    </section>

    <!-- 动态 -->
    <section class="view" id="view-feed">
      <div id="feedBody"></div>
    </section>

    <!-- 地图 -->
    <section class="view" id="view-map">
      <div class="card" style="padding:10px 14px">
        <div class="h-row"><span class="h-title">遭遇地图</span><span class="sub" id="mapCount"></span></div>
        <div class="sub" style="margin-top:4px">展示你的图鉴精灵被遇到的地点 · 点击标记查看</div>
      </div>
      <div id="mapTab"></div>
      <div id="mapList" style="margin-top:12px"></div>
    </section>

    <!-- 社区 -->
    <section class="view" id="view-community">
      <div class="seg" id="cSeg"></div>
      <button class="btn" style="margin-bottom:12px" onclick="openNewReport()">🆘 发现受伤/生病的小动物，登记救助信息</button>
      <div class="pl-bar"><a href="javascript:PLAN.openGuide()">📖 救助规范</a> · <a href="javascript:PLAN.openPublic()">📊 救助公示</a> · <a href="javascript:PLAN.openTag()">🏷️ 点位铭牌</a> · <span>救助项目定向认捐 · 用途受限 · 不预存 · 不设付费点</span></div>
      <div id="reportList"></div>
    </section>

    <!-- 医院 -->
    <section class="view" id="view-hospital"><div id="hospitalBody" class="loading">加载中…</div></section>

    <!-- 我的 -->
    <section class="view" id="view-me"><div id="meBody"></div></section>
  </main>

  <nav class="tabbar">
    <button data-tab="pokedex" class="on" onclick="switchTab('pokedex')"><span class="ic">📕</span>图鉴</button>
    <button data-tab="feed" onclick="switchTab('feed')"><span class="ic">🌈</span>动态</button>
    <button data-tab="map" onclick="switchTab('map')"><span class="ic">🗺️</span>地图</button>
    <button data-tab="community" onclick="switchTab('community')"><span class="ic">🆘</span>社区</button>
    <button data-tab="hospital" onclick="switchTab('hospital')"><span class="ic">🏥</span>医院</button>
    <button data-tab="me" onclick="switchTab('me')"><span class="ic">👤</span>我的</button>
  </nav>

  <div id="modalRoot"></div>
</div>
"""

JS = r"""
const PAW_SVG = 'data:image/svg+xml,'+encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" width="30" height="38"><path d="M15 0C6.7 0 0 6.4 0 14.3c0 6.6 4.6 9.6 8.8 11.4 2.4 1 3.4 2.6 3.9 5.1L15 38l2.3-7.2c.5-2.5 1.5-4.1 3.9-5.1 4.2-1.8 8.8-4.8 8.8-11.4C30 6.4 23.3 0 15 0z" fill="%23ff8a3d"/><circle cx="15" cy="14" r="5.5" fill="%23fff"/></svg>')
const PAW_PLACEHOLDER = 'data:image/svg+xml,'+encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" width="300" height="300"><rect width="300" height="300" rx="24" fill="#f1f3ee"/><text x="150" y="180" font-size="96" text-anchor="middle">🐾</text></svg>');

/* ================= 初始化 =================
   数据层：本文件由 Python 服务端提供，读写统一走 /api（数据存在服务器 data.json），
   图片/视频上传到服务器 uploads/ 目录。换设备、多人访问共享同一份数据。
   身份：登录后拿到令牌，所有请求带 Authorization，服务端据此判断归属与权限。 */
const GUEST = { id:'guest', name:'未登录', email:'' };
/* DEMO 默认为 false：数据一律走服务器。保留该变量名，代码里少量 DEMO 分支不会报错 */
const DEMO = false;

const TOKEN_KEY = 'pk_token_v1';
function getToken(){ try{ return localStorage.getItem(TOKEN_KEY) || ''; }catch(e){ return ''; } }
function setToken(t){
  try{ t ? localStorage.setItem(TOKEN_KEY, t) : localStorage.removeItem(TOKEN_KEY); }catch(e){}
}
function authHeaders(extra){
  const h = Object.assign({}, extra || {});
  const t = getToken();
  if(t) h['Authorization'] = 'Bearer ' + t;
  return h;
}

const API = {
  async call(op, payload){
    const r = await fetch('/api/' + op, {
      method:'POST',
      headers: authHeaders({'Content-Type':'application/json'}),
      body: JSON.stringify(payload || {})
    });
    let j = null;
    try{ j = await r.json(); }catch(e){ throw new Error('服务端返回异常（HTTP '+r.status+'）'); }
    if(r.status === 401){ setToken(''); onAuthLost(); }
    if(!r.ok) throw new Error((j && j.error) || ('请求失败 HTTP '+r.status));
    return j;
  }
};

/* 与 Supabase 风格保持一致的链式查询，落到 /api/query */
function serverDB(table){
  const q = { table, op:'select', filters:[], orderBy:null, limitN:null, mode:null, payload:null, count:false };
  const run = async ()=>{
    try{
      const j = await API.call('query', q);
      /* hidden：服务端按好友关系折叠掉的内容的公开摘要（条数/昵称/头像），无正文无图片 */
      return { data:j.data, count:j.count, hidden:j.hidden||null, error:null };
    }catch(e){
      console.warn('数据操作失败', e);
      return { data:null, hidden:null, error:{ message:e.message || String(e) } };
    }
  };
  const b = {
    select(cols='*', opt){ if(opt && opt.count) q.count = true; return b; },
    insert(row){ q.op='insert'; q.payload=row; return b; },
    update(patch){ q.op='update'; q.payload=patch; return b; },
    delete(){ q.op='delete'; return b; },
    eq(col,val){ q.filters.push([col,val]); return b; },
    order(col, opt){ q.orderBy = { col, asc: !(opt && opt.ascending===false) }; return b; },
    limit(n){ q.limitN = n; return b; },
    single(){ q.mode='single'; return b; },
    maybeSingle(){ q.mode='maybe'; return b; },
    then(res, rej){ return run().then(res, rej); }
  };
  return b;
}
const localDB = serverDB;
function dbf(t){ return serverDB(t); }

/* ---- 媒体：上传到服务器 / 由服务器返回 URL ---- */
const memMedia = new Map();
const mediaCache = new Map();
/* 媒体缓存（预留） */
function mediaPut(key, blob){ memMedia.set(key, blob); }
async function mediaGet(key){ return memMedia.get(key) || null; }

/** 上传文件 → 返回可直接放进 <img src> 的 URL（/uploads/xxx.jpg） */
async function uploadFile(file, folder){
  const fd = new FormData();
  fd.append('file', file, (file && file.name) || 'upload.jpg');
  fd.append('folder', folder || 'misc');
  const r = await fetch('/api/upload', { method:'POST', headers: authHeaders(), body: fd });
  let j = null;
  try{ j = await r.json(); }catch(e){ throw new Error('上传失败（HTTP '+r.status+'）'); }
  if(r.status === 401){ setToken(''); onAuthLost(); }
  if(!r.ok || !j.path) throw new Error((j && j.error) || '上传失败');
  return j.path;                       /* 形如 /uploads/pokedex/1699xxxx.jpg */
}

/** 把记录里的媒体字段解析成可显示的 URL（兼容旧数据里存的内联 data: 与 local:// 键） */
async function mediaURL(path){
  if(!path) return null;
  if(/^(data:|https?:|\/)/i.test(path)) return path;
  if(path.startsWith('local://')){
    const blob = memMedia.get(path.slice(8));
    if(blob) return URL.createObjectURL(blob);
    throw new Error('本地媒体已丢失');
  }
  return path;
}
function resolveMediaPath(path){ return path || null; }

/* ---- 试用示例数据（首次打开时填充，方便直接看到完整流程） ---- */
function demoCover(emoji, c1, c2){
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="480" height="360"><defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="${c1}"/><stop offset="1" stop-color="${c2}"/></linearGradient></defs><rect width="480" height="360" fill="url(#g)"/><circle cx="240" cy="176" r="132" fill="#ffffff" opacity="0.2"/><text x="240" y="252" font-size="168" text-anchor="middle">${emoji}</text></svg>`;
  return 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(svg);
}
/* 透明背景版的示例“抠图” */
function demoCut(emoji){
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="480" height="360"><text x="240" y="268" font-size="220" text-anchor="middle">${emoji}</text></svg>`;
  return 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(svg);
}


/* 老数据补字段（示例精灵的抠图 / 宠物状态 / 审核演示样本） */

/* 审核台演示样本：保证第一次打开 admin.html 时有待审数据可走流程（只补一次） */
function demoAuditSeed(){
  if(DEMO_DB.auditSeeded) return;
  DEMO_DB.auditSeeded = true;
  const R = DEMO_DB.rows || (DEMO_DB.rows = {});
  const now = Date.now(), H = 3600000;
  const hasPendingH = (R.hospitals||[]).some(h=>h.status==='pending');
  if(!hasPendingH){
    demoTable('hospitals').push({
      id: ++DEMO_DB.seq.hospitals, owner_id:'demo-hosp-2', name:'暖爪动物医院',
      license_no:'91310115MA1K8P7X2B',
      license_path: demoCover('📄','#dbeafe','#93c5fd'),
      address:'上海市浦东新区张杨路 500 号', phone:'021-5888 1234',
      intro:'社区宠物诊疗 · 流浪动物救助协作，可提供术后观察床位',
      status:'pending', created_at:new Date(now - 26*H).toISOString()
    });
  }
  const hasPendingF = (R.fundraisers||[]).some(f=>f.status==='pending_review');
  if(!hasPendingF){
    demoTable('fundraisers').push({
      id: ++DEMO_DB.seq.fundraisers, rescue_id:1, owner_id:'demo-hosp-2',
      hospital_name:'暖爪动物医院', title:'三花猫后腿骨折内固定手术',
      target:3200, raised:0, status:'pending_review',
      created_at:new Date(now - 5*H).toISOString()
    });
  }
  demoSave();
}

const S = { user:null, hospital:null, admin:false, tab:'pokedex',
  dex:[], reports:[], cFilter:'all', models:null, visionModel:null,
  profile:null, feed:{ posts:[], likes:[], comments:[], reposts:[], filter:'all', openComments:{}, hidden:null } };

const ST_MAP = { open:['待救助','b-open'], captured:['已捕捉','b-captured'], fundraising:['定向认捐中','b-fundraising'],
  treating:['救治中','b-treating'], adoptable:['待领养','b-adoptable'], adopted:['已领养','b-adopted'], released:['已放生','b-released'] };

function esc(s){ return String(s??'').replace(/[&<>"']/g, c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c])); }
/* 头像值：预设 emoji，或从相册上传得到的图片路径（/uploads/…、local://…、data:）。
   统一渲染成 <img data-media> 交给 attachMedia 解析；emoji 原样输出。 */
function avHTML(v){
  const s = String(v==null || v==='' ? '🐦' : v);
  if(/^(data:|https?:|blob:|local:\/\/|\/uploads\/)/i.test(s))
    return `<img class="av-img" data-media="${esc(s)}" alt="头像">`;
  return esc(s);
}
/* 个人主页背景图：有值就渲染成铺满 hero 的 <img>，交给 attachMedia 解析 */
function coverHTML(v){
  const s = String(v==null ? '' : v);
  if(/^(data:|https?:|blob:|local:\/\/|\/uploads\/)/i.test(s))
    return `<img class="cover-img" data-media="${esc(s)}" alt="主页背景">`;
  return '';
}
function myCover(){ return (S.profile&&S.profile.cover) || (S.user&&S.user.cover) || ''; }
function toast(msg, ms=2400){ const t=document.createElement('div'); t.className='toast'; t.textContent=msg; document.body.appendChild(t); setTimeout(()=>t.remove(), ms); }
/* 按钮忙碌态：禁用 + 改文案，结束后恢复 */
function busy(el, isBusy, label){
  if(!el) return;
  if(isBusy){
    if(el.dataset.txt===undefined) el.dataset.txt = el.innerHTML;
    el.disabled = true;
    el.style.opacity = '.65';
    el.style.pointerEvents = 'none';
    if(label) el.textContent = label;
  }else{
    el.disabled = false;
    el.style.opacity = '';
    el.style.pointerEvents = '';
    if(el.dataset.txt!==undefined){ el.innerHTML = el.dataset.txt; delete el.dataset.txt; }
  }
}
function money(n){ return '¥' + Number(n||0).toFixed(2).replace(/\.00$/,''); }
function fmtTime(ts){ if(!ts) return ''; const d=new Date(ts); return `${d.getMonth()+1}月${d.getDate()}日 ${String(d.getHours()).padStart(2,'0')}:${String(d.getMinutes()).padStart(2,'0')}`; }
function stBadge(st){ const [t,c]=ST_MAP[st]||[st,'b-open']; return `<span class="badge ${c}">${t}</span>`; }
function needLogin(){ return false; }
function myName(){ return (S.user && S.user.name) || (S.profile && S.profile.name) || '训练家'; }
function myAvatar(){ return (S.profile && S.profile.avatar) || (S.user && S.user.avatar) || '🐦'; }
function starsOf(v){ v=Math.round(Number(v)||0); return '★'.repeat(v)+'☆'.repeat(5-v); }

async function attachMedia(rootEl){
  const nodes = [...rootEl.querySelectorAll('[data-media]')];
  await Promise.all(nodes.map(async n=>{
    try{ const url = coverSrc(await mediaURL(n.dataset.media)); n.src=url; n.dataset.media=''; }
    catch(e){ n.outerHTML='<span class="sub">[媒体加载失败]</span>'; }
  }));
}

/* ================= 图片压缩 ================= */
function compressImage(file, maxSide=900, quality=.82){
  return new Promise(resolve=>{
    let done = false;
    const finish = v => { if(!done){ done = true; clearTimeout(timer); resolve(v); } };
    const fallback = () => finish(file);          /* 解码失败时退回原图，不阻塞流程 */
    const timer = setTimeout(fallback, 8000);     /* 兜底：任何情况下都不卡死 */
    try{
      const img = new Image();
      const fr = new FileReader();
      fr.onerror = fallback;
      fr.onload = ()=>{
        img.onload = ()=>{
          try{
            let {width:w, height:h} = img;
            if(!w || !h) return fallback();
            if(Math.max(w,h)>maxSide){ const k=maxSide/Math.max(w,h); w=Math.round(w*k); h=Math.round(h*k); }
            const cv=document.createElement('canvas'); cv.width=w; cv.height=h;
            cv.getContext('2d').drawImage(img,0,0,w,h);
            cv.toBlob(b=>{
              if(!b) return fallback();
              finish(new File([b], 'photo.jpg', {type:'image/jpeg'}));
            }, 'image/jpeg', quality);
          }catch(e){ fallback(); }
        };
        img.onerror = fallback;
        img.src = fr.result;
      };
      fr.readAsDataURL(file);
    }catch(e){ fallback(); }
  });
}
function fileToDataURL(file){ return new Promise((res,rej)=>{ const fr=new FileReader(); fr.onload=()=>res(fr.result); fr.onerror=rej; fr.readAsDataURL(file); }); }

/* ================= 身份：登录 / 注册 / 主机 ================= */
let AG = { mode:'login', setup:false, invite:'', showing:false };

function agErr(msg){
  const el = document.getElementById('agErr');
  if(el){ el.textContent = msg; el.classList.add('on'); }
}

function onAuthLost(){
  if(AG.showing) return;
  AG.setup = false;
  mountAuthGate('login');
  toast('登录已失效，请重新登录');
}

function mountAuthGate(mode){
  AG.mode = mode || 'login';
  AG.showing = true;
  let g = document.getElementById('authGate');
  if(!g){ g = document.createElement('div'); g.id = 'authGate'; document.body.appendChild(g); }
  g.classList.add('on');
  renderAuthGate();
}

function renderAuthGate(){
  const g = document.getElementById('authGate');
  if(!g) return;
  const urlCode = (new URLSearchParams(location.search).get('invite') || '').toUpperCase();
  if(urlCode && !AG.invite) AG.invite = urlCode;
  const setup = !!AG.setup;
  const reg = !setup && AG.mode === 'register';
  const tabs = setup ? '' : `<div class="auth-tabs">
      <button class="${reg?'':'on'}" onclick="AG.mode='login';renderAuthGate()">登录</button>
      <button class="${reg?'on':''}" onclick="AG.mode='register';renderAuthGate()">用分享码加入</button>
    </div>`;
  let head, fields, btnText;
  if(setup){
    head = `<div class="notice">第一次启动，先创建<b>主机账号</b>。<br>
      主机就是这台电脑，负责保存所有人的数据，也是唯一能进审核台的人。</div>`;
    fields = `<label class="fl">主机昵称</label>
      <input id="agName" maxlength="12" placeholder="例如：小王" autocomplete="off">
      <label class="fl">PIN 密码（4-8 位数字）</label>
      <input id="agPin" type="password" inputmode="numeric" maxlength="8" placeholder="登录用，别忘">
      <label class="fl">再输一次 PIN</label>
      <input id="agPin2" type="password" inputmode="numeric" maxlength="8">`;
    btnText = '创建主机并进入';
  }else if(reg){
    head = `<div class="notice">凭分享码加入：分享码由主机在「主机管理」里生成。</div>`;
    fields = `<label class="fl">分享码</label>
      <input id="agCode" maxlength="12" placeholder="PK-XXXX" value="${esc(AG.invite||'')}" autocomplete="off" style="letter-spacing:2px;font-weight:700">
      <label class="fl">昵称</label>
      <input id="agName" maxlength="12" placeholder="大家会看到这个名字" autocomplete="off">
      <label class="fl">PIN 密码（4-8 位数字）</label>
      <input id="agPin" type="password" inputmode="numeric" maxlength="8">`;
    btnText = '注册并进入';
  }else{
    head = `<div class="notice">输入昵称和 PIN 登录。第一次加入的成员请切到「用分享码加入」。</div>`;
    fields = `<label class="fl">昵称</label>
      <input id="agName" maxlength="12" placeholder="你的昵称" autocomplete="off">
      <label class="fl">PIN 密码</label>
      <input id="agPin" type="password" inputmode="numeric" maxlength="8">`;
    btnText = '登录';
  }
  g.innerHTML = `<div class="auth-card">
    <div class="auth-hero">
      <div class="paw">🐾</div>
      <h2>现实版宝可梦</h2>
      <p>局域网多人协作 · 数据保存在主机</p>
    </div>
    ${tabs}
    ${head}
    ${fields}
    <div class="auth-err" id="agErr"></div>
    <button class="btn" id="agGo" style="margin-top:16px" onclick="submitAuth()">${btnText}</button>
    <div class="auth-tip">${setup?'创建后即可生成分享码，把家人朋友拉进来':'忘记 PIN 请联系主机重置'}</div>
  </div>`;
  const first = g.querySelector('input');
  if(first) setTimeout(()=>{ try{ first.focus(); }catch(e){} }, 120);
}

async function submitAuth(){
  const val = id => { const e = document.getElementById(id); return e ? String(e.value || '').trim() : ''; };
  const name = val('agName'), pin = val('agPin');
  const code = (val('agCode') || AG.invite || '').toUpperCase();
  if(!name) return agErr('请填写昵称');
  if(!/^\d{4,8}$/.test(pin)) return agErr('PIN 需要 4-8 位数字');
  if(AG.setup && pin !== val('agPin2')) return agErr('两次输入的 PIN 不一致');
  if(AG.mode === 'register' && !AG.setup && !code) return agErr('请填写主机给你的分享码');
  const btn = document.getElementById('agGo');
  busy(btn, true, '处理中…');
  try{
    let path = '/api/auth/login', payload = { name, pin };
    if(AG.setup){ path = '/api/auth/setup'; }
    else if(AG.mode === 'register'){ path = '/api/auth/register'; payload.code = code; }
    const r = await fetch(path, {
      method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify(payload)
    });
    const j = await r.json().catch(()=>({ error:'服务端没有响应' }));
    if(!r.ok) throw new Error(j.error || ('请求失败 HTTP '+r.status));
    setToken(j.token);
    S.user = j.user;
    AG.showing = false;
    const gate = document.getElementById('authGate');
    if(gate) gate.classList.remove('on');
    toast(AG.setup ? '主机账号已创建 🎉' : ('欢迎，' + (j.user.name || '')));
    await startApp();
  }catch(e){
    agErr(e.message || String(e));
    busy(btn, false);
  }
}

/* ---- 右上角账号菜单 ---- */
function authClick(){
  if(!S.user) return mountAuthGate('login');
  const u = S.user, host = u.role === 'host';
  openModal(`
    <h3>${myAvatar()} ${esc(myName())}</h3>
    <div class="sub" style="margin-top:2px">
      ${host ? '👑 主机 · 负责保存所有人的数据' : '🙋 成员'}
      ${myFriendNo() ? ' · 编号 <span class="code-badge">' + esc(fmtFriendNo(myFriendNo())) + '</span>' : ''}
      ${u.created_at ? ' · 加入于 ' + fmtTime(u.created_at) : ''}
    </div>
    <div class="grid2" style="margin-top:14px">
      <button class="btn sec" onclick="closeModal();switchTab('me')">个人主页</button>
      <button class="btn sec" onclick="closeModal();openEditProfile()">编辑资料</button>
    </div>
    <button class="btn sec" style="margin-top:10px" onclick="closeModal();openCutSettings()">✂️ 抠图设置${ENH.enabled()?'（增强已开）':''}</button>
    <button class="btn sec" style="margin-top:10px" onclick="closeModal();openFriends()">👥 我的好友（查找 / 加好友）${(S.friendSummary && S.friendSummary.pending_count) ? ' · ' + S.friendSummary.pending_count + ' 条新申请' : ''}</button>
    ${host ? `<button class="btn" style="margin-top:10px" onclick="closeModal();openHostPanel()">⚙️ 主机管理（分享码 / 成员）</button>` : ''}
    <button class="btn sec" style="margin-top:10px" onclick="doLogout()">退出登录</button>
    <div class="auth-tip">登录状态保存在这台设备的浏览器里，换设备需重新登录</div>`);
}

async function doLogout(){
  try{ await fetch('/api/auth/logout', { method:'POST', headers: authHeaders() }); }catch(e){}
  setToken('');
  S.user = null; S.profile = null; S.hospital = null;
  closeModal();
  AG.setup = false;
  mountAuthGate('login');
  toast('已退出登录');
}

/* ---- 主机管理 ---- */
async function openHostPanel(){
  openModal('<div class="loading">载入主机信息…</div>');
  try{
    const r = await fetch('/api/host/overview', { headers: authHeaders() });
    const j = await r.json().catch(()=>({ error:'主机信息读取失败' }));
    if(!r.ok) throw new Error(j.error || ('HTTP '+r.status));
    const inv = j.invite || {};
    const base = location.origin;
    /* 优先用服务端算好的局域网地址；主机若在 127.0.0.1 打开，location.origin 会是无效地址 */
    const joinURL = j.join_url || (inv.code ? (base + '/?invite=' + inv.code) : base + '/');
    window._hostInfo = j;
    const members = (j.members || []);
    openModal(`
      <h3>⚙️ 主机管理</h3>
      <div class="sub">这台设备就是服务器，所有人的数据都存在这里</div>
      <div class="share-big" style="margin-top:12px">
        <div class="lbl">分享码</div>
        <div class="code">${esc(inv.code || '——')}</div>
        <div class="sub">已加入 ${members.length} 人${inv.max_uses?(' · 本码限 '+inv.max_uses+' 人'):' · 不限人数'}</div>
      </div>
      <div class="share-url">
        <div class="lbl">📤 发给别人，就是发下面这条链接</div>
        <div class="url">${esc(joinURL)}</div>
        <div class="tip">对方点开（或扫下方二维码）→ 填昵称 + PIN 注册即可加入。换了 WiFi、IP 变了或换了新分享码，请回来重新复制最新的。</div>
      </div>
      <div class="grid2" style="margin-top:10px">
        <button class="btn sec" onclick="copyText('${esc(joinURL)}','加入链接已复制，粘贴到微信发给对方')">复制加入链接</button>
        <button class="btn sec" onclick="window.open('/qr','_blank')">显示二维码</button>
      </div>
      <button class="btn sec" style="margin-top:8px" onclick="hostInvite('rotate')">换一个新分享码（旧码立即失效）</button>

      <div class="h-title" style="margin:18px 0 4px">👥 成员（${members.length}）</div>
      ${members.length ? members.map(m=>`
        <div class="host-row">
          <div class="hav">${avHTML(m.avatar || '🐦')}</div>
          <div class="hinfo">
            <b>${esc(m.name)}${m.status!=='active'?'<span class="badge off">已停用</span>':'<span class="badge">成员</span>'}</b>
            <span>${m.last_login ? '最近登录 ' + fmtTime(m.last_login) : '还没登录过'}</span>
          </div>
          <div style="display:flex;gap:6px;flex-wrap:wrap;justify-content:flex-end">
            <button class="btn sm sec" onclick="hostUser('${m.id}','${m.status==='active'?'disable':'enable'}')">${m.status==='active'?'停用':'启用'}</button>
            <button class="btn sm sec" onclick="hostUser('${m.id}','reset_pin')">重置PIN</button>
          </div>
        </div>`).join('') : '<div class="sub">还没有成员加入，把上面的分享码发给他们就行</div>'}

      <div class="h-title" style="margin:18px 0 8px">🛠 主机工具</div>
      <button class="btn sec" onclick="openAdminFromApp()">打开审核台（仅主机可进）</button>
      <div class="danger-zone" style="margin-top:12px">
        <div style="font-size:13px;font-weight:700;color:#a13b2c">危险操作</div>
        <div class="sub" style="margin:4px 0 10px">清空所有业务数据（账号和分享码保留），无法恢复</div>
        <button class="btn danger" onclick="hostReset()">清空并重置数据</button>
      </div>`);
  }catch(e){
    openModal(`<h3>⚙️ 主机管理</h3><div class="auth-err on">${esc(e.message || String(e))}</div>
      <button class="btn sec" style="margin-top:12px" onclick="closeModal()">关闭</button>`);
  }
}

function copyText(txt, msg){
  try{
    if(navigator.clipboard && navigator.clipboard.writeText){
      navigator.clipboard.writeText(txt).then(()=>toast(msg||'已复制')).catch(()=>fallbackCopy(txt,msg));
    }else fallbackCopy(txt,msg);
  }catch(e){ fallbackCopy(txt,msg); }
}
function fallbackCopy(txt, msg){
  const ta = document.createElement('textarea');
  ta.value = txt; ta.style.position='fixed'; ta.style.opacity='0';
  document.body.appendChild(ta); ta.select();
  try{ document.execCommand('copy'); toast(msg||'已复制'); }catch(e){ toast('复制失败，请手动长按选择'); }
  ta.remove();
}

async function hostInvite(action){
  if(action === 'rotate' && !confirm('换新分享码后，旧码立即失效。确定吗？')) return;
  try{
    const r = await fetch('/api/host/invite', {
      method:'POST', headers: authHeaders({'Content-Type':'application/json'}),
      body: JSON.stringify({ action })
    });
    const j = await r.json();
    if(!r.ok) throw new Error(j.error || '操作失败');
    toast('已生成新分享码：' + (j.code || ''));
    openHostPanel();
  }catch(e){ toast(e.message || '操作失败'); }
}

async function hostUser(id, action){
  let pin = null;
  if(action === 'reset_pin'){
    pin = prompt('给这位成员设置新的 4-8 位数字 PIN');
    if(!pin) return;
    if(!/^\d{4,8}$/.test(pin)) return toast('PIN 需要 4-8 位数字');
  }
  if(action === 'disable' && !confirm('停用后该成员会立即被踢下线，确定吗？')) return;
  try{
    const r = await fetch('/api/host/user', {
      method:'POST', headers: authHeaders({'Content-Type':'application/json'}),
      body: JSON.stringify({ id, action, pin })
    });
    const j = await r.json();
    if(!r.ok) throw new Error(j.error || '操作失败');
    toast(action === 'reset_pin' ? 'PIN 已重置，请把新 PIN 告诉 TA' : '已更新');
    openHostPanel();
  }catch(e){ toast(e.message || '操作失败'); }
}

function openAdminFromApp(){
  window.open('/admin?t=' + encodeURIComponent(getToken()), '_blank');
}

async function hostReset(){
  if(!confirm('这会清空所有图鉴、动态、救助信息等业务数据，账号与分享码保留。继续？')) return;
  if(!confirm('再确认一次：清空后无法恢复。')) return;
  try{
    const r = await fetch('/api/reset', { method:'POST', headers: authHeaders() });
    const j = await r.json();
    if(!r.ok) throw new Error(j.error || '重置失败');
    toast('数据已清空并重建示例');
    closeModal();
    refreshAll();
  }catch(e){ toast(e.message || '重置失败'); }
}

function openTrialInfo(){
  openModal(`
    <h3>🐾 现实版宝可梦 · 局域网协作</h3>
    <div class="notice">主机开启服务，其他人用分享码加入，数据全部保存在主机。</div>
    <div class="sub" style="line-height:1.9">
      · 加入方式：向主机索取分享码 → 「用分享码加入」注册昵称和 PIN<br>
      · 加好友：我的 → 我的好友，搜昵称或 8 位编号发出申请，对方同意后即成为好友<br>
      · 数据文件为 data.json，图片在 uploads 目录，备份时一起拷走即可<br>
      · 审核台仅主机可进：我的 → 主机管理 → 打开审核台
    </div>
    <div class="grid2" style="margin-top:14px">
      <button class="btn sec" onclick="closeModal()">知道了</button>
      <button class="btn" onclick="closeModal();authClick()">我的账号</button>
    </div>`);
}

/* ================= 登录后 ================= */
async function afterLogin(){
  if(!S.user) return;
  S.demo = true;
  S.admin = (S.user.role === 'host');
  const btn = document.getElementById('hdAuthBtn');
  if(btn) btn.textContent = myName();
  try{
    const { data } = await dbf('hospitals').select('*').eq('owner_id', S.user.id).maybeSingle();
    S.hospital = data || null;
  }catch(e){ S.hospital = null; }
  /* 个人资料：优先用账号资料，profiles 只作为展示补充 */
  try{
    const { data: prof } = await dbf('profiles').select('*').eq('owner_id', S.user.id).maybeSingle();
    S.profile = Object.assign({}, prof || {}, {
      name: S.user.name || (prof && prof.name) || '训练家',
      avatar: (prof && prof.avatar) || S.user.avatar || '🐦',
      cover: (prof && prof.cover) || S.user.cover || '',
      bio: (prof && prof.bio) || S.user.bio || ''
    });
    if(btn) btn.textContent = myName();
  }catch(e){ console.warn('资料加载失败', e); }
  await ensureModels();
}
function refreshAll(){
  S.user = S.user || GUEST;
  afterLogin().then(()=>{ renderMe(); renderHospitalTab(); }).catch(e=>console.warn(e));
  /* 各视图独立渲染，任何一个出错都不影响其他页面 */
  [renderPokedex, renderFeed, renderCommunity, renderMe, renderHospitalTab].forEach(fn=>{
    try{ fn(); }catch(e){ console.warn('渲染失败', fn.name, e); }
  });
}

/* ================= 模型 ================= */
async function ensureModels(){
  if(S.models) return;
  try{
    const r = await fetch('/api/models');
    const j = await r.json();
    const list = Array.isArray(j.models)? j.models : [];
    S.models = list.filter(m=>m.disabled!==true);
    S.visionModel = S.models.find(m=>m.supportsImages===true) || null;
  }catch(e){ S.models=[]; }
}

/* ================= 导航 ================= */
function switchTab(tab){
  S.tab=tab;
  document.querySelectorAll('.view').forEach(v=>v.classList.remove('active'));
  document.getElementById('view-'+tab).classList.add('active');
  document.querySelectorAll('.tabbar button').forEach(b=>b.classList.toggle('on', b.dataset.tab===tab));
  if(tab==='pokedex') loadPokedex();
  if(tab==='feed') renderFeed();
  if(tab==='map'){ loadPokedex(true).then(()=>initMapTab()); }
  if(tab==='community') loadReports();
  if(tab==='hospital') renderHospitalTab();
  if(tab==='me') renderMe();
}

/* ================= 图鉴 ================= */
async function loadPokedex(silent){
  if(!S.user){ document.getElementById('dexGrid').innerHTML = `<div class="empty" style="grid-column:1/-1"><span class="big">🐾</span>图鉴加载中…<br><button class="btn sm" style="margin-top:12px" onclick="openTrialInfo()">查看试用说明</button></div>`; document.getElementById('dexStats').innerHTML=''; document.getElementById('dexFilter').innerHTML=''; return; }
  if(!silent) document.getElementById('dexGrid').innerHTML='<div class="loading" style="grid-column:1/-1">加载图鉴…</div>';
  const { data, error } = await dbf('pokedex').select('*').eq('owner_id', S.user.id).order('created_at',{ascending:false});
  if(error){ toast('图鉴加载失败：'+error.message); return; }
  S.dex = data||[];
  await stripAutoAttrs(S.dex);
  renderPokedex();
}

/* 老数据清理：把以前自动生成的属性/描述/数值删掉，并让旧排版卡面重画 */
const AUTO_FIELDS = ['species','element','rarity','look','description','stats'];
async function stripAutoAttrs(list){
  const todo = (list||[]).filter(d => AUTO_FIELDS.some(k => d[k] !== undefined && d[k] !== null));
  if(!todo.length) return;
  const patch = { species:null, element:null, rarity:null, look:null, description:null, stats:null, card_path:null };
  todo.forEach(d => Object.assign(d, patch));
  await Promise.all(todo.map(d => {
    try{ return Promise.resolve(dbf('pokedex').update(patch).eq('id', d.id)).catch(()=>{}); }
    catch(e){ return null; }
  }));
}
function renderPokedex(){
  const grid=document.getElementById('dexGrid'), stats=document.getElementById('dexStats'), fl=document.getElementById('dexFilter');
  if(!S.user) return loadPokedex();
  stats.innerHTML = `<div class="h-row"><span class="h-title">我的图鉴</span><span class="sub">${S.dex.length} 只伙伴</span></div>`;
  fl.innerHTML = '';
  const list = S.dex;
  if(!list.length){ grid.innerHTML = `<div class="empty" style="grid-column:1/-1"><span class="big">📷</span>还没有精灵，点击右下角相机去扫描身边的小动物吧！</div>`; return; }
  grid.innerHTML = list.map(d=>{
    const cover = d.cutout_path ? coverSrc(d.cutout_path) : coverSrc(d.photo_path);
    return `<div class="dex-card" onclick="showCard(${d.id})">
      <div class="ph">${d.card_path
        ? `<img data-media="${esc(d.card_path)}" class="cover cf" alt="${esc(d.name)}">`
        : cover?`<img data-media="${esc(cover)}" class="${d.cutout_path?'pop':'cover'}" alt="${esc(d.name)}">`:('🐾')}</div>
      <div class="info">
        <div class="h-row" style="justify-content:space-between"><span class="nm">${esc(d.name)}</span></div>
        <div class="sp">${fmtTime(d.created_at)} 收录</div>
      </div></div>`;
  }).join('');
  attachMedia(grid);
}
async function showCard(id){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  openModal(`
    <h3>${esc(d.name)}</h3>
    <div class="sub">收录于 ${fmtTime(d.created_at)}</div>
    <div id="cardFaceBox" style="margin:12px 0 4px">${d.card_path?`<img class="cardface-img" data-media="${esc(d.card_path)}" alt="卡面" onclick="saveCardFace(${d.id})">`:'<div class="loading" style="border-radius:18px">🎨 正在绘制卡面…</div>'}</div>
    <div class="tiny" style="margin:2px 0 6px">${d.card_path?'👆 点卡面可保存图片':'首次打开会自动把照片画成这张卡面'}</div>
    <div id="petBox">${petStageHTML(d)}</div>
    <div class="tiny" style="margin-top:6px">点它会和你互动 · 喂食 / 摸摸 / 玩耍 会提升亲密度</div>
    <div class="sub" style="margin-top:10px">📍 ${d.lat
      ? `遭遇地点（约）：${(+d.lat).toFixed(2)}, ${(+d.lng).toFixed(2)} <a class="link" href="javascript:closeModal();switchTab('map')">在地图查看</a> · <a class="link" href="javascript:openGeoPicker(${d.id})">调整</a>`
      : `<a class="link" href="javascript:openGeoPicker(${d.id})">补标记遭遇地点</a>（还没在地图上留下爪印）`}</div>
    <div class="grid2" style="margin-top:14px">
      <button class="btn sm" onclick="PLAN.openArchive(${d.id})">📜 档案与命名权</button>
      <button class="btn sec sm" onclick="PLAN.checkin(${d.id})">🏷️ 点位打卡</button>
    </div>
    <div class="grid3" style="margin-top:8px">
      <button class="btn sec sm" onclick="saveCardFace(${d.id})">🖼️ 保存卡面</button>
      <button class="btn sec sm" onclick="openRecut(${d.id})">✂️ 重新抠图</button>
      <button class="btn danger sm" onclick="delEntry(${d.id})">放归</button>
    </div>`);
  await attachMedia(document.getElementById('modalRoot'));
  /* 没有卡面就现画一张 */
  if(!d.card_path){
    const path = await ensureCardFace(d);
    const box = document.getElementById('cardFaceBox');
    if(box && path){
      box.innerHTML = `<img class="cardface-img" src="${await mediaURL(path)}" alt="卡面" onclick="saveCardFace(${d.id})">`;
    }else if(box){ box.innerHTML = '<div class="notice">卡面生成失败（缺少照片）</div>'; }
  }
}
async function saveCardFace(id){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  try{
    let path = d.card_path;
    if(!path) path = await ensureCardFace(d, true);
    if(!path) return toast('还没有照片，画不了卡面');
    const a = document.createElement('a');
    a.href = await mediaURL(path); a.download = `${d.name}-卡面.png`;
    document.body.appendChild(a); a.click(); a.remove();
    toast('卡面已保存 🎴');
  }catch(e){ toast('保存失败：'+(e.message||e)); }
}

async function delEntry(id){
  if(!confirm('确定把这只精灵从图鉴放归吗？')) return;
  const { data, error } = await dbf('pokedex').delete().eq('id', id).select();
  if(error) return toast('删除失败：'+error.message);
  if(!data.length) return toast('无法删除（可能不属于你）');
  toast('已放归 🌿'); closeModal(); loadPokedex();
}

/* ---- 扫描 / 识别 / 抠图 / 虚拟动物 ---- */
let scanCtx = { file:null, dataURL:null, ai:null, cutoutBlob:null, cutoutURL:null, userBBox:null };
let scanBoxDrag = null;
const delay = ms => new Promise(r=>setTimeout(r, ms));

function openScan(){
  if(needLogin()) return;
  scanCtx = { file:null, dataURL:null, ai:null, cutoutBlob:null, cutoutURL:null, userBBox:null };
  scanBoxDrag = null;
  openModal(`
    <h3>📷 扫描小动物</h3>
    <div class="sub">拍照或从相册选一张照片 · 只会识别真实小动物</div>
    <div id="scanStep1">
      <div class="pick-row">
        <label class="pick"><span class="pi">📷</span><span class="pt">拍照</span>
          <input type="file" accept="image/*" capture="environment" onchange="handleScanFile(this)"></label>
        <label class="pick"><span class="pi">🖼️</span><span class="pt">从相册选择</span>
          <input type="file" accept="image/*" onchange="handleScanFile(this)"></label>
      </div>
      <div id="scanPrev"></div>
      <div id="scanGoWrap" style="display:none;margin-top:12px">
        <button class="btn" id="scanGo" onclick="runScan()">开始识别</button>
      </div>
    </div>
    <div id="scanStep2" style="display:none"></div>
    <div class="tiny">识别与抠图都在本机浏览器完成，照片不会外传。含人脸 / 门牌的照片请先打码。${ENH.enabled()&&ENH.isHttp()?' · 增强抠图已开':''}
      <a href="javascript:openCutSettings()" style="margin-left:6px; color:var(--green-d); font-weight:700">✂️ 抠图设置</a></div>`);
}

async function handleScanFile(input){
  const f = input.files?.[0]; if(!f) return;
  const prev = document.getElementById('scanPrev');
  const wrap = document.getElementById('scanGoWrap');
  if(prev) prev.innerHTML = '<div class="sub" style="margin-top:10px">正在读取照片…</div>';
  try{
    const cf = await compressImage(f);
    scanCtx.file = cf;
    scanCtx.dataURL = await fileToDataURL(cf);
    scanCtx.userBBox = null; scanBoxDrag = null;
    if(prev){
      /* 预览图外面套一层 overlay：用户在扫描页就能直接拖框圈主体，
         这个框会作为 GrabCut 的初始化，比任何自动猜框都准。 */
      prev.innerHTML = `
        <div class="scan-box-wrap" id="scanBoxWrap">
          <img id="scanBoxImg" class="scan-preview" alt="">
          <canvas id="scanBoxCv"></canvas>
        </div>
        <div class="scan-box-tools">
          <span class="tiny" id="scanBoxTip">在照片上拖一个框圈住主体，抠图更准；不框也可以直接识别</span>
          <button class="btn sec sm" onclick="scanBoxClear()">清除框</button>
        </div>`;
      const im = document.getElementById('scanBoxImg');
      im.onerror = ()=>{
        scanCtx.dataURL = null;
        prev.innerHTML = '<div class="notice">这个图片格式浏览器无法预览（如 iPhone 的 HEIC），请换成 JPG / PNG 再试。</div>';
      };
      im.onload = ()=> scanBoxInit();
      im.src = scanCtx.dataURL;
    }
    if(wrap) wrap.style.display = 'block';
  }catch(e){
    if(prev) prev.innerHTML = '<div class="notice">读取照片失败，请换一张再试。</div>';
    toast('读取照片失败：'+(e.message||e));
  }
}

/* ---------- 扫描页框选主体（作为 GrabCut 初始化） ---------- */
function scanBoxInit(){
  const img = document.getElementById('scanBoxImg');
  const cv = document.getElementById('scanBoxCv');
  if(!img || !cv) return;
  const fit = ()=>{
    const r = img.getBoundingClientRect();
    if(!r.width || !r.height) return;
    cv.width = Math.round(r.width);
    cv.height = Math.round(r.height);
    cv.style.width = r.width + 'px';
    cv.style.height = r.height + 'px';
    scanBoxPaint();
  };
  if(img.complete && img.naturalWidth) fit();
  else img.onload = fit;
  if(cv.dataset.bound) return;
  cv.dataset.bound = '1';
  cv.addEventListener('pointerdown', scanBoxDown);
  cv.addEventListener('pointermove', scanBoxMove);
  cv.addEventListener('pointerup', scanBoxUp);
  cv.addEventListener('pointercancel', scanBoxUp);
}
function scanBoxPt(e){
  const cv = document.getElementById('scanBoxCv');
  const r = cv.getBoundingClientRect();
  return { x: Math.max(0, Math.min(r.width, e.clientX - r.left)),
           y: Math.max(0, Math.min(r.height, e.clientY - r.top)) };
}
function scanBoxPaint(){
  const cv = document.getElementById('scanBoxCv');
  if(!cv || !cv.width) return;
  const ctx = cv.getContext('2d');
  ctx.clearRect(0, 0, cv.width, cv.height);
  let box = null;
  if(scanBoxDrag){
    box = [Math.min(scanBoxDrag.x0,scanBoxDrag.x1), Math.min(scanBoxDrag.y0,scanBoxDrag.y1),
           Math.abs(scanBoxDrag.x1-scanBoxDrag.x0), Math.abs(scanBoxDrag.y1-scanBoxDrag.y0)];
  } else if(scanCtx.userBBox){
    const b = scanCtx.userBBox;
    box = [b[0]*cv.width, b[1]*cv.height, b[2]*cv.width, b[3]*cv.height];
  }
  if(!box) return;
  const x = box[0], y = box[1], w = box[2], h = box[3];
  ctx.save();
  ctx.fillStyle = 'rgba(10,24,16,.42)';
  ctx.beginPath();
  ctx.rect(0, 0, cv.width, cv.height);
  ctx.rect(x, y, w, h);
  ctx.fill('evenodd');
  ctx.strokeStyle = '#3a9e6e';
  ctx.lineWidth = Math.max(2, cv.width/300);
  ctx.strokeRect(x, y, w, h);
  ctx.restore();
}
function scanBoxDown(e){
  const cv = document.getElementById('scanBoxCv');
  if(!cv) return;
  const p = scanBoxPt(e);
  scanBoxDrag = { x0:p.x, y0:p.y, x1:p.x, y1:p.y };
  scanCtx.userBBox = null;
  try{ cv.setPointerCapture(e.pointerId); }catch(_){}
  scanBoxPaint();
  e.preventDefault();
}
function scanBoxMove(e){
  if(!scanBoxDrag) return;
  const p = scanBoxPt(e);
  scanBoxDrag.x1 = p.x; scanBoxDrag.y1 = p.y;
  scanBoxPaint();
  e.preventDefault();
}
function scanBoxUp(e){
  const cv = document.getElementById('scanBoxCv');
  if(!scanBoxDrag || !cv) return;
  const d = scanBoxDrag; scanBoxDrag = null;
  const w = Math.abs(d.x1 - d.x0), h = Math.abs(d.y1 - d.y0);
  if(w < cv.width*0.06 || h < cv.height*0.06){
    scanCtx.userBBox = null; scanBoxPaint();
    return toast('框太小了，重新画一个');
  }
  scanCtx.userBBox = [Math.min(d.x0,d.x1)/cv.width, Math.min(d.y0,d.y1)/cv.height, w/cv.width, h/cv.height];
  scanBoxPaint();
  const tip = document.getElementById('scanBoxTip');
  if(tip) tip.textContent = '已框住主体 ✅ 点「开始识别」即可（再拖一次可重画）';
  toast('已框住主体，抠图会更准');
}
function scanBoxClear(){
  scanCtx.userBBox = null; scanBoxDrag = null;
  scanBoxPaint();
  const tip = document.getElementById('scanBoxTip');
  if(tip) tip.textContent = '在照片上拖一个框圈住主体，抠图更准；不框也可以直接识别';
}

/* 识别：只判定是否动物 + 定位主体（不再生成任何属性/数值/描述） */
async function recognizeAnimal(dataURL){
  if(!dataURL) return { ok:false, reason:'no_image' };
  await Promise.race([ensureModels(), delay(2500)]);
  if(!S.visionModel) return { ok:false, reason:'no_ai' };
  let j = null;
  try{
    const r = await fetch('/api/vision', {
      method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ image:dataURL })
    });
    j = await r.json();
    if(!r.ok) return { ok:false, reason:'error', message:(j && j.error) || ('HTTP '+r.status) };
  }catch(e){ return { ok:false, reason:'error', message:e.message }; }
  if(!j || j.ok !== true){
    if(j && j.reason === 'not_animal') return { ok:false, reason:'not_animal', data:j };
    return { ok:false, reason:'bad_json' };
  }
  return { ok:true, data:{ bbox: j.bbox || null } };
}

async function runScan(){
  const btn = document.getElementById('scanGo');
  if(!scanCtx.dataURL) return toast('请先拍照或选择照片');
  busy(btn, true, 'AI 识别中…');
  let r = null;
  try{ r = await recognizeAnimal(scanCtx.dataURL); }
  catch(e){ console.warn('识别异常', e); r = { ok:false, reason:'error', message:e.message }; }
  busy(btn, false);
  if(r.reason === 'not_animal') return renderNotAnimal();
  scanCtx.ai = r.ok ? r.data : null;
  await prepareCutout();
  const tip = r.ok ? '🤖 已确认是小动物并自动抠图，取个名字就能收服'
    : (r.reason==='no_ai' ? '🧪 当前拿不到识别模型，已按照片完成抠图，直接命名收服'
    : '🧪 这次没能确认，也可以直接命名收服');
  openScanForm(tip);
}

function renderNotAnimal(){
  const step1 = document.getElementById('scanStep1');
  const step2 = document.getElementById('scanStep2');
  if(step1) step1.style.display = 'none';
  if(step2){
    step2.style.display = 'block';
    step2.innerHTML = `
      <div class="notice-warn" style="margin-top:0">
        <b>没有识别到小动物</b><br>
        这张照片看起来是物品、风景或图案。图鉴只收录真实的小动物（猫、狗、鸟、鱼、兔子等）。
      </div>
      <div id="scanPrev2" style="margin-top:10px"></div>
      <button class="btn" style="margin-top:14px" onclick="openScan()">重新拍照 / 换一张</button>`;
    if(scanCtx.dataURL){
      const img = document.createElement('img');
      img.className = 'scan-preview';
      img.src = scanCtx.dataURL;
      document.getElementById('scanPrev2').appendChild(img);
    }
  }
}

/* ---------- 智能抠图 v3（自适应主体框 + 颜色模型 + 软边 alpha + 边缘去色） ---------- */
function loadImage(src){
  return new Promise((res,rej)=>{
    const img = new Image();
    img.onload = ()=>res(img);
    img.onerror = ()=>rej(new Error('图片解码失败'));
    img.src = src;
  });
}
function canvasToBlob(cv){
  return new Promise(res=>cv.toBlob(b=>res(b), 'image/png'));
}
const CUT_MAX_SIDE = 1280;
const CUT_BINS = 32768;                     // 5bit/通道 颜色量化

function cutBin(px,i){ return ((px[i]>>3)<<10) | ((px[i+1]>>3)<<5) | (px[i+2]>>3); }

/* 归一化 bbox → 像素矩形（外扩，留出边缘）；不像 bbox 就返回 null */
function bboxRect(bbox,w,h){
  if(!Array.isArray(bbox)||bbox.length<4) return null;
  let [x,y,bw,bh] = bbox.map(Number);
  if(![x,y,bw,bh].every(v=>isFinite(v))) return null;
  if(Math.max(bw,bh) > 1.5){ x/=w; y/=h; bw/=w; bh/=h; }     // 模型返回了像素值
  if(x<0||y<0||bw<=0||bh<=0||x>=1||y>=1) return null;
  bw = Math.min(bw,1-x); bh = Math.min(bh,1-y);
  if(bw<0.05||bh<0.05) return null;
  const ex = 0.12*bw, ey = 0.12*bh;
  const x0 = Math.max(0,x-ex)*w, y0 = Math.max(0,y-ey)*h;
  const x1 = Math.min(1,x+bw+ex)*w, y1 = Math.min(1,y+bh+ey)*h;
  if(x1-x0 < w*0.1 || y1-y0 < h*0.1) return null;
  return [Math.round(x0), Math.round(y0), Math.round(x1)-1, Math.round(y1)-1];
}

/* 直方图 → 3x3x3 平滑后的概率表（让模型对相近颜色有泛化） */
function smoothProb(counts,total){
  const out = new Float32Array(CUT_BINS);
  for(let r=0;r<32;r++) for(let g=0;g<32;g++) for(let b=0;b<32;b++){
    let s = 0;
    for(let dr=-1;dr<=1;dr++){
      const rr=r+dr; if(rr<0||rr>31) continue;
      for(let dg=-1;dg<=1;dg++){
        const gg=g+dg; if(gg<0||gg>31) continue;
        for(let db=-1;db<=1;db++){
          const bb=b+db; if(bb<0||bb>31) continue;
          s += counts[(rr<<10)|(gg<<5)|bb] * (dr?0.5:1) * (dg?0.5:1) * (db?0.5:1);
        }
      }
    }
    out[(r<<10)|(g<<5)|b] = s;
  }
  const norm = 1/Math.max(1,total*8);
  for(let i=0;i<CUT_BINS;i++) out[i] *= norm;
  return out;
}

/* 可分离 3 抽头模糊（用于边缘抗锯齿） */
function blurAlpha(a,w,h,passes){
  let src=a, dst=new Uint8Array(w*h);
  for(let p=0;p<passes;p++){
    for(let y=0;y<h;y++){
      const row=y*w;
      for(let x=0;x<w;x++){
        const l=src[row+(x>0?x-1:0)], c=src[row+x], r=src[row+(x<w-1?x+1:x)];
        dst[row+x] = (l + c*2 + r) >> 2;
      }
    }
    const t=src; src=dst; dst=t;
  }
  return src;
}

/* 两遍倒角距离变换：mask 为 1 的地方距离为 0，其余为到最近 1 的距离 */
function distTransform(mask, w, h){
  const INF = 1e7, d = new Float32Array(w*h);
  for(let i=0;i<w*h;i++) d[i] = mask[i] ? 0 : INF;
  const A = 1, B = 1.4142136;
  for(let y=0;y<h;y++) for(let x=0;x<w;x++){
    const i=y*w+x; let v=d[i]; if(v===0) continue;
    if(x>0) v=Math.min(v,d[i-1]+A);
    if(y>0) v=Math.min(v,d[i-w]+A);
    if(x>0&&y>0) v=Math.min(v,d[i-w-1]+B);
    if(x<w-1&&y>0) v=Math.min(v,d[i-w+1]+B);
    d[i]=v;
  }
  for(let y=h-1;y>=0;y--) for(let x=w-1;x>=0;x--){
    const i=y*w+x; let v=d[i]; if(v===0) continue;
    if(x<w-1) v=Math.min(v,d[i+1]+A);
    if(y<h-1) v=Math.min(v,d[i+w]+A);
    if(x<w-1&&y<h-1) v=Math.min(v,d[i+w+1]+B);
    if(x>0&&y<h-1) v=Math.min(v,d[i+w-1]+B);
    d[i]=v;
  }
  return d;
}

/* 没有 AI 主体框时：用「和画面边缘颜色的差异」找显著区域的外接框 */
function autoROI(px, w, h){
  const B = Math.max(2, Math.round(Math.min(w,h)*0.02));
  let br=0,bg=0,bb=0,cnt=0;
  for(let y=0;y<h;y+=2) for(let x=0;x<w;x+=2){
    if(!(x<B||y<B||x>=w-B||y>=h-B)) continue;
    const p=(y*w+x)*4; if(px[p+3]<16) continue;
    br+=px[p]; bg+=px[p+1]; bb+=px[p+2]; cnt++;
  }
  if(cnt < 40) return null;
  br/=cnt; bg/=cnt; bb/=cnt;
  const sw = Math.ceil(w/2), sh = Math.ceil(h/2);
  const sal = new Uint8Array(sw*sh);
  let tot = 0;
  for(let y=0;y<sh;y++) for(let x=0;x<sw;x++){
    const p = ((y*2)*w + x*2)*4;
    if(px[p+3]<16) continue;
    const dr=px[p]-br, dg=px[p+1]-bg, db=px[p+2]-bb;
    if(dr*dr+dg*dg+db*db > 2400){ sal[y*sw+x]=1; tot++; }
  }
  if(tot < sw*sh*0.015) return null;
  const seen = new Uint8Array(sw*sh), st = new Int32Array(sw*sh);
  let best = null;
  for(let s=0;s<sw*sh;s++){
    if(!sal[s]||seen[s]) continue;
    let top=0, area=0, x0=sw, y0=sh, x1=0, y1=0;
    seen[s]=1; st[top++]=s;
    while(top>0){
      const j=st[--top]; area++;
      const x=j%sw, y=(j/sw)|0;
      if(x<x0)x0=x; if(x>x1)x1=x; if(y<y0)y0=y; if(y>y1)y1=y;
      if(x>0   && sal[j-1] && !seen[j-1]){ seen[j-1]=1; st[top++]=j-1; }
      if(x<sw-1&& sal[j+1] && !seen[j+1]){ seen[j+1]=1; st[top++]=j+1; }
      if(y>0   && sal[j-sw]&& !seen[j-sw]){ seen[j-sw]=1; st[top++]=j-sw; }
      if(y<sh-1&& sal[j+sw]&& !seen[j+sw]){ seen[j+sw]=1; st[top++]=j+sw; }
    }
    if(!best || area>best.area) best={area,x0,y0,x1,y1};
  }
  if(!best) return null;
  const pad = 0.06;
  const bx=best.x0*2, by=best.y0*2, bw=(best.x1-best.x0+1)*2, bh=(best.y1-best.y0+1)*2;
  const X  = Math.max(0, Math.round(bx - bw*pad));
  const Y  = Math.max(0, Math.round(by - bh*pad));
  const X1 = Math.min(w-1, Math.round(bx + bw + bw*pad));
  const Y1 = Math.min(h-1, Math.round(by + bh + bh*pad));
  if(X1-X < w*0.08 || Y1-Y < h*0.08) return null;
  return [X,Y,X1,Y1];
}

/**
 * 抠图主函数
 * @param img      图片元素
 * @param strength weak | auto | strong
 * @param bbox     AI 返回的主体框（归一化 或 像素）
 */
/* ==========================================================================
   抠图设置：增强抠图开关（默认关）
   ========================================================================== */
function openCutSettings(){
  const on = ENH.enabled();
  openModal(`
    <h3>✂️ 抠图设置</h3>
    <div class="sub" style="margin-top:2px">默认用本地算法；想要商品级边缘可打开增强抠图</div>

    <div class="card" style="margin-top:14px; padding:14px; box-shadow:none; border:1px solid var(--line)">
      <div class="h-row" style="justify-content:space-between">
        <div style="flex:1; min-width:0">
          <div class="h-title" style="font-size:15px">增强抠图 <span id="enBadge" class="en-badge ${on?'':'off'}">${on?'已开启':'默认关'}</span></div>
          <div class="sub" style="margin-top:4px; line-height:1.6">
            端上 AI 模型（u2netp）在本机跑，毛发、半透明、复杂背景更干净。<br>
            <b style="color:var(--green-d)">抠图在你这台设备的浏览器里完成，原图不上传</b>。
          </div>
        </div>
        <label class="en-switch"><input type="checkbox" id="enToggle" ${on?'checked':''} onchange="toggleEnhance(this)"><span class="track"></span></label>
      </div>
      <div id="enState" class="en-state"></div>
      <div class="en-progress" id="enProg" style="display:none"><i id="enProgBar"></i></div>
      <div class="en-note">
        开启后首次使用会从主机加载约 <b>15MB</b> 模型，之后每次抠图约 1~2 秒（手机端稍慢）。<br>
        模型由主机通过 <b>engine/</b> 提供（同一局域网，不连互联网）；连上主机后首次使用自动加载。<br>
        关掉开关随时回到原来的本地算法，效果与改动前完全一致。
      </div>
    </div>

    <button class="btn" style="margin-top:14px" onclick="closeModal()">完成</button>`);
  updateEnhanceState();
}

function toggleEnhance(el){
  const on = !!el.checked;
  ENH.setEnabled(on);
  const badge = document.getElementById('enBadge');
  if(badge){ badge.textContent = on?'已开启':'默认关'; badge.className = 'en-badge '+(on?'':'off'); }
  if(on){
    /* 打开时后台预热模型，让设置页显示就绪状态；失败也不影响使用 */
    updateEnhanceState(true);
    ENH.load().then(()=>updateEnhanceState()).catch(()=>updateEnhanceState());
  }else{
    updateEnhanceState();
  }
  try{ toast(on?'增强抠图已开启（首次会准备模型）✂️':'已回到本地算法'); }catch(_){}
}

function updateEnhanceState(loading){
  const box = document.getElementById('enState');
  const prog = document.getElementById('enProg');
  const bar = document.getElementById('enProgBar');
  if(!box) return;
  if(!ENH.enabled()){
    box.innerHTML = '当前：<b>本地算法</b>（默认，改动前效果）';
    if(prog) prog.style.display='none';
    return;
  }
  if(!ENH.isHttp()){
    box.innerHTML = '<span class="warn">当前是 file:// 直接打开，增强抠图不可用</span><br>请通过主机地址（http://）访问本程序；现在会自动用本地算法。';
    if(prog) prog.style.display='none';
    return;
  }
  if(ENH._sess){
    box.innerHTML = '<span class="ok">● 模型已就绪</span> · u2netp / ONNX Runtime Web（本机推理）';
    if(prog) prog.style.display='none';
    return;
  }
  if(ENH._fail){
    box.innerHTML = '<span class="warn">● 模型未就绪</span>：'+esc(ENH._fail)+'<br>本次抠图会自动使用本地算法。';
    if(prog) prog.style.display='none';
    return;
  }
  if(loading || ENH._loading){
    box.innerHTML = '正在准备模型（首次约 16MB，请稍候）…';
    if(prog){ prog.style.display='block'; if(bar) bar.style.width='45%'; }
    return;
  }
  box.innerHTML = '开关已打开，下次抠图时自动加载模型。';
  if(prog) prog.style.display='none';
}



/* ==========================================================================
   增强抠图（可选 · 端上模型）
   --------------------------------------------------------------------------
   默认关闭 → 完全走下面的本地算法，结果与改动前逐像素一致。
   开启后 → ONNX Runtime Web 在成员自己的浏览器里跑 u2netp，原图不上传外网；
            模型与运行时由主机通过 /engine/ 提供（同一局域网，不连互联网）。
   任何一步失败（模型缺失 / 加载失败 / 推理异常）都自动降级回本地算法。
   ========================================================================== */
const ENH_KEY = 'pk_enhance_cut_v1';
const ENH_CFG = {
  base: 'engine/',                    // 相对页面地址
  runtime: 'ort.bundle.min.mjs',
  model: 'u2netp.onnx',
  side: 320,                          // u2netp 输入边长
  mean: [0.485, 0.456, 0.406],
  std:  [0.229, 0.224, 0.225],
  /* 三档软阈值：压掉低置信半透明，减少白边；auto 档是猫图标定出的最优值 */
  levels: { weak:[0.10,0.90], auto:[0.18,0.86], strong:[0.26,0.82] }
};
const ENH = {
  _ort:null, _sess:null, _loading:null, _fail:null,
  enabled(){ try{ return localStorage.getItem(ENH_KEY)==='1'; }catch(e){ return false; } },
  setEnabled(v){ try{ v ? localStorage.setItem(ENH_KEY,'1') : localStorage.removeItem(ENH_KEY); }catch(e){} },
  isHttp(){ return location.protocol==='http:' || location.protocol==='https:'; },
  fileOK(){ return this.isHttp(); },     // file:// 下动态 import 会被浏览器拦，直接判定不可用
  url(f){ return new URL(ENH_CFG.base+f, location.href).href; },

  /* 惰性加载 ORT + 会话；并发只加载一次；失败记下来供设置页显示 */
  load(){
    if(this._sess) return Promise.resolve(this._sess);
    if(this._loading) return this._loading;
    if(!this.fileOK()) return Promise.reject(new Error('当前是 file:// 打开，请通过主机地址（http://）访问'));
    this._loading = (async()=>{
      const ort = await import(this.url(ENH_CFG.runtime));
      ort.env.wasm.numThreads = 1;          // 单线程，无需 COOP/COEP，不破坏页面的地图脚本
      ort.env.logLevel = 'error';
      const sess = await ort.InferenceSession.create(this.url(ENH_CFG.model),
        { executionProviders:['wasm'], graphOptimizationLevel:'all' });
      this._ort = ort; this._sess = sess; this._fail = null;
      return sess;
    })().catch(e=>{
      this._fail = (e && e.message) || String(e);
      this._loading = null;
      throw e;
    });
    return this._loading;
  },

  /* 端上模型抠一张图：返回与本地算法相同结构的 {blob,url,muted,coverage} */
  async cutout(img, strength='auto', bbox=null){
    const sess = await this.load();
    const ort = this._ort;
    const M = ENH_CFG.side;
    const SW = img.width || img.naturalWidth || 1, SH = img.height || img.naturalHeight || 1;

    /* 工作尺度：与本地算法一致，避免输出尺寸忽大忽小 */
    const scale = Math.min(1, CUT_MAX_SIDE/Math.max(SW,SH));
    const w = Math.max(8, Math.round(SW*scale)), h = Math.max(8, Math.round(SH*scale));
    const base = document.createElement('canvas'); base.width=w; base.height=h;
    const bc = base.getContext('2d', {willReadFrequently:true});
    bc.drawImage(img, 0, 0, w, h);
    const basePx = bc.getImageData(0,0,w,h).data;

    /* ROI：有用户框/AI 框就框选裁切送模型（更准），否则整图 */
    let roi = null;
    const r = bboxRect(bbox, w, h);
    if(r){ roi = [r[0], r[1], r[2]-r[0]+1, r[3]-r[1]+1]; }
    const rx = roi?Math.round(roi[0]):0, ry = roi?Math.round(roi[1]):0;
    const rw = roi?Math.max(2,Math.round(roi[2])):w, rh = roi?Math.max(2,Math.round(roi[3])):h;

    /* 前处理：ROI → 320×320，ImageNet 归一化，NCHW float32 */
    const inCv = document.createElement('canvas'); inCv.width=M; inCv.height=M;
    const ic = inCv.getContext('2d', {willReadFrequently:true});
    if(roi) ic.drawImage(base, rx,ry,rw,rh, 0,0,M,M);
    else    ic.drawImage(base, 0,0,w,h, 0,0,M,M);
    const d = ic.getImageData(0,0,M,M).data;
    const inp = new Float32Array(3*M*M);
    const mn=ENH_CFG.mean, sd=ENH_CFG.std;
    for(let i=0;i<M*M;i++){
      inp[i]         = (d[i*4]  /255 - mn[0]) / sd[0];
      inp[M*M+i]     = (d[i*4+1]/255 - mn[1]) / sd[1];
      inp[2*M*M+i]   = (d[i*4+2]/255 - mn[2]) / sd[2];
    }
    const feeds = {};
    feeds[sess.inputNames[0]] = new ort.Tensor('float32', inp, [1,3,M,M]);
    const out = await sess.run(feeds);
    const raw = out[sess.outputNames[0]].data;   // 已过 sigmoid，值域 0..1

    /* 后处理：min-max 归一化 + 三档软阈值（输出本就是 0..1，绝不再套 sigmoid） */
    let lo=Infinity, hi=-Infinity;
    for(let i=0;i<raw.length;i++){ const v=raw[i]; if(v<lo)lo=v; if(v>hi)hi=v; }
    const span = Math.max(1e-6, hi-lo);
    const lv = ENH_CFG.levels[strength] || ENH_CFG.levels.auto;
    const a0=lv[0], a1=lv[1], k=1/Math.max(1e-6, a1-a0);
    const aCv = document.createElement('canvas'); aCv.width=M; aCv.height=M;
    const ac = aCv.getContext('2d', {willReadFrequently:true});
    const aim = ac.createImageData(M,M);
    for(let i=0;i<M*M;i++){
      let a = ((raw[i]-lo)/span - a0) * k;
      a = a<0?0:(a>1?1:a);
      aim.data[i*4]=255; aim.data[i*4+1]=255; aim.data[i*4+2]=255;
      aim.data[i*4+3]=Math.round(a*255);
    }
    ac.putImageData(aim, 0, 0);

    /* 把 320 的 alpha 平滑放大、贴回工作尺度的 ROI 区域 */
    const fullA = document.createElement('canvas'); fullA.width=w; fullA.height=h;
    const fa = fullA.getContext('2d', {willReadFrequently:true});
    fa.imageSmoothingEnabled = true; fa.imageSmoothingQuality = 'high';
    if(roi) fa.drawImage(aCv, 0,0,M,M, rx,ry,rw,rh);
    else    fa.drawImage(aCv, 0,0,M,M, 0,0,w,h);
    const am = fa.getImageData(0,0,w,h).data;
    const alpha = new Uint8Array(w*h);
    for(let i=0;i<w*h;i++) alpha[i] = am[i*4+3];

    /* 保色提实：模型对细结构（尾巴/耳朵尖）常整条判成半透明，
       但它们的颜色其实和实心前景一致 —— 这类像素提回不透明，
       只有「前景色与背景色的混合」（真毛边）才保留半透明。 */
    ENH.solidifyByColor(alpha, basePx, w, h);
    /* 模型在尾巴末端这类细结构上常留 1~3px 低 alpha 缝，先补实接回主体 */
    ENH.bridgeGaps(alpha, w, h);
    /* 只清掉「远离主体」的极小孤立杂点；紧邻主体的尾巴/胡须碎块一律保留 */
    ENH.pruneIslands(alpha, w, h);

    /* 裁到主体外接框（与本地算法一致的 4% 留边） */
    let minX=w, minY=h, maxX=-1, maxY=-1;
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){
      if(alpha[y*w+x] > 6){
        if(x<minX)minX=x; if(x>maxX)maxX=x; if(y<minY)minY=y; if(y>maxY)maxY=y;
      }
    }
    if(maxX<0) throw new Error('模型没能识别出主体');
    const pad = Math.round(Math.max(maxX-minX, maxY-minY)*0.04);
    const cx0=Math.max(0,minX-pad), cy0=Math.max(0,minY-pad);
    const cx1=Math.min(w-1,maxX+pad), cy1=Math.min(h-1,maxY+pad);
    const outW=cx1-cx0+1, outH=cy1-cy0+1;
    const outCv=document.createElement('canvas'); outCv.width=outW; outCv.height=outH;
    const oc=outCv.getContext('2d'); const oid=oc.createImageData(outW,outH);
    for(let y=0;y<outH;y++)for(let x=0;x<outW;x++){
      const si=(y+cy0)*w+(x+cx0), di=(y*outW+x)*4;
      oid.data[di]  =basePx[si*4]; oid.data[di+1]=basePx[si*4+1]; oid.data[di+2]=basePx[si*4+2];
      oid.data[di+3]=alpha[si];
    }
    oc.putImageData(oid,0,0);
    const blob = await canvasToBlob(outCv);
    if(!blob) throw new Error('抠图导出失败');
    /* 边缘去污：半透明像素用邻近实色反解，贴到任何底色都不泛白/绿边 */
    const clean = await ENH.decontaminate(outCv);
    return { blob: clean || blob, url:URL.createObjectURL(clean||blob), muted:false,
             coverage: 0, engine:'u2netp' };
  },

  /* 保色提实：对半透明像素，用「最近实心前景像素」的颜色做参考；
     颜色与参考色接近（说明它本就是纯前景色、只是被判半透明）→ 提回不透明。
     真正的毛边是前景色与背景色的混合，离参考色远，会保持半透明。 */
  solidifyByColor(alpha, px, w, h){
    const n = w*h;
    const SOLID = 237;                          // alpha>=0.93 视作实心
    const col = new Uint8Array(n*3);            // 每个像素最近实心色
    const seen = new Uint8Array(n);
    const q = new Int32Array(n);
    let qh = 0, qt = 0;
    for(let i=0;i<n;i++){
      if(alpha[i] >= SOLID){
        seen[i]=1; q[qt++]=i;
        col[i*3]=px[i*4]; col[i*3+1]=px[i*4+1]; col[i*3+2]=px[i*4+2];
      }
    }
    while(qh < qt){
      const i = q[qh++], x = i%w, y = (i/w)|0;
      const r=col[i*3], g=col[i*3+1], b=col[i*3+2];
      if(x>0){ const j=i-1; if(!seen[j]){ seen[j]=1; col[j*3]=r; col[j*3+1]=g; col[j*3+2]=b; q[qt++]=j; } }
      if(x<w-1){ const j=i+1; if(!seen[j]){ seen[j]=1; col[j*3]=r; col[j*3+1]=g; col[j*3+2]=b; q[qt++]=j; } }
      if(y>0){ const j=i-w; if(!seen[j]){ seen[j]=1; col[j*3]=r; col[j*3+1]=g; col[j*3+2]=b; q[qt++]=j; } }
      if(y<h-1){ const j=i+w; if(!seen[j]){ seen[j]=1; col[j*3]=r; col[j*3+1]=g; col[j*3+2]=b; q[qt++]=j; } }
    }
    const TOL = 55, TOL2 = 99;                  // 颜色距离：纯前景 / 过渡
    for(let i=0;i<n;i++){
      const a = alpha[i];
      if(a <= 26 || a >= SOLID || !seen[i]) continue;
      const dr=px[i*4]-col[i*3], dg=px[i*4+1]-col[i*3+1], db=px[i*4+2]-col[i*3+2];
      const d = Math.sqrt(dr*dr+dg*dg+db*db);
      if(d < TOL) alpha[i] = Math.max(a, 246);            // 纯前景色 → 提实
      else if(d < TOL2){                                  // 接近 → 部分提升
        const t = (TOL2-d)/(TOL2-TOL);
        alpha[i] = Math.round(a + (246-a)*t*0.6);
      }
    }
  },

  /* 缝隙桥接：u2netp 对尾巴末端/细长结构会留下 1~3px 的低 alpha 缝，导致视觉上「断开一截」。
     规则很保守：一个半透明像素若被「左右」或「上下」两个高 alpha 像素夹住，它就是一条缝而
     不是背景，按轮补实并向外扩散，最多 3 轮把窄缝接回主体。完全通透(α<24)与已实心(α>128)
     的像素一律不动，所以不会把耳朵内侧、胡须间隙这类真背景补实。 */
  bridgeGaps(alpha, w, h){
    for(let it=0; it<3; it++){
      const src = alpha.slice();          // 快照，避免同一轮内连锁扩散
      let changed = 0;
      for(let y=0;y<h;y++){
        for(let x=0;x<w;x++){
          const i = y*w + x;
          if(src[i] > 128 || src[i] < 24) continue;
          const L = x>0   && src[i-1] > 128;
          const R = x<w-1 && src[i+1] > 128;
          const U = y>0   && src[i-w] > 128;
          const D = y<h-1 && src[i+w] > 128;
          if((L&&R) || (U&&D)){ alpha[i] = 170; changed++; }
        }
      }
      if(!changed) break;
    }
  },

  /* 保守孤岛清理（距离感知）：
     半透明毛发/尾巴被 alpha 阈值切断后，会形成若干紧邻主体的小连通块 —— 它们是真实
     结构，绝不能按面积删（按面积硬删会把尾巴末梢整条删断，上一版就踩了这个坑）。
     这里只删「远离主体」的极小孤立点：面积 ≤64px 且整块离主块边界 >30px。
     主块距离用多源 BFS 一次算到全图，O(n)；大块残留不碰，交给精修页处理。 */
  pruneIslands(alpha, w, h){
    const n = w*h;
    const lab = new Int32Array(n).fill(-1);
    const stk = new Int32Array(n);
    const sizes = [];
    let id = 0;
    for(let s=0;s<n;s++){
      if(alpha[s] <= 128 || lab[s] >= 0) continue;
      let top = 0, area = 0;
      lab[s] = id; stk[top++] = s;
      while(top > 0){
        const i = stk[--top]; area++;
        const x = i%w, y = (i/w)|0;
        if(x>0){ const j=i-1; if(alpha[j]>128 && lab[j]<0){ lab[j]=id; stk[top++]=j; } }
        if(x<w-1){ const j=i+1; if(alpha[j]>128 && lab[j]<0){ lab[j]=id; stk[top++]=j; } }
        if(y>0){ const j=i-w; if(alpha[j]>128 && lab[j]<0){ lab[j]=id; stk[top++]=j; } }
        if(y<h-1){ const j=i+w; if(alpha[j]>128 && lab[j]<0){ lab[j]=id; stk[top++]=j; } }
      }
      sizes.push(area); id++;
    }
    if(sizes.length <= 1) return;
    let maxId = 0;
    for(let k=1;k<sizes.length;k++) if(sizes[k] > sizes[maxId]) maxId = k;

    /* 多源 BFS：每个像素到「主块边界」的最短 4 邻域距离（单位权，每点最多入队一次） */
    const INF = 0x3fffffff;
    const dist = new Int32Array(n); dist.fill(INF);
    const q = new Int32Array(n); let qh = 0, qt = 0;
    for(let i=0;i<n;i++) if(lab[i] === maxId){ dist[i] = 0; q[qt++] = i; }
    while(qh < qt){
      const i = q[qh++], x = i%w, y = (i/w)|0, dv = dist[i] + 1;
      if(x>0){ const j=i-1; if(dv < dist[j]){ dist[j]=dv; q[qt++]=j; } }
      if(x<w-1){ const j=i+1; if(dv < dist[j]){ dist[j]=dv; q[qt++]=j; } }
      if(y>0){ const j=i-w; if(dv < dist[j]){ dist[j]=dv; q[qt++]=j; } }
      if(y<h-1){ const j=i+w; if(dv < dist[j]){ dist[j]=dv; q[qt++]=j; } }
    }

    /* 非主块只要「面积够大」或「有像素紧邻主体」就保留；否则才抹掉 */
    const MAX_AREA = 64, FAR = 30;
    const keep = new Uint8Array(sizes.length); keep[maxId] = 1;
    for(let i=0;i<n;i++){
      const L = lab[i];
      if(L < 0 || L === maxId || keep[L]) continue;
      if(sizes[L] > MAX_AREA || dist[i] <= FAR) keep[L] = 1;
    }
    for(let i=0;i<n;i++){
      const L = lab[i];
      if(L >= 0 && !keep[L]) alpha[i] = 0;
    }
  },

  /* 反解半透明像素的前景色，压掉背景色渗边 */
  async decontaminate(cv){
    try{
      const w=cv.width, h=cv.height;
      const cx=cv.getContext('2d', {willReadFrequently:true});
      const im=cx.getImageData(0,0,w,h), d=im.data;
      const solid=new Uint8Array(w*h);
      for(let i=0;i<w*h;i++) if(d[i*4+3]>=250) solid[i]=1;
      for(let i=0;i<w*h;i++){
        const a=d[i*4+3];
        if(a<20 || a>=250) continue;
        const x=i%w, y=(i/w)|0;
        let sr=0,sg=0,sb=0,n=0;
        for(let dy=-3;dy<=3 && n<8;dy++)for(let dx=-3;dx<=3;dx++){
          const nx=x+dx, ny=y+dy;
          if(nx<0||ny<0||nx>=w||ny>=h) continue;
          const j=ny*w+nx;
          if(!solid[j]) continue;
          sr+=d[j*4]; sg+=d[j*4+1]; sb+=d[j*4+2]; n++;
          if(n>=8) break;
        }
        if(n>0){
          const t=a/255, inv=1-t;
          d[i*4]  =Math.round(sr/n*t + d[i*4]  *inv);
          d[i*4+1]=Math.round(sg/n*t + d[i*4+1]*inv);
          d[i*4+2]=Math.round(sb/n*t + d[i*4+2]*inv);
        }
      }
      cx.putImageData(im,0,0);
      return await canvasToBlob(cv);
    }catch(e){ return null; }
  }
};

async function cutoutFromImage(img, strength='auto', bbox=null){
  /* 可选增强抠图：默认关闭时这里完全跳过，本地算法一行不动；
     开启后任何异常都自动降级回本地算法，不让抠图失败。 */
  if(ENH.enabled()){
    try{
      const r = await ENH.cutout(img, strength, bbox);
      if(r) return r;
    }catch(e){
      console.warn('增强抠图不可用，已降级到本地算法：', e);
      try{ toast('增强抠图没就绪，已用本地算法 ✂️'); }catch(_){}
    }
  }
  const sw = img.width || img.naturalWidth || 1;
  const sh = img.height || img.naturalHeight || 1;

  /* ---- 阶段 A：在 320 长边的缩略图上定 ROI ----
     低分辨率下墙面、垫子这类大块背景颜色更一致，显著性连通块不会被打碎，
     定出的主体框更稳；随后在 CUT_MAX_SIDE 尺度上做真正的精修。 */
  const A_SIDE = 320;
  const aScale = Math.min(1, A_SIDE/Math.max(sw,sh));
  const aW = Math.max(8, Math.round(sw*aScale));
  const aH = Math.max(8, Math.round(sh*aScale));
  const aCv = document.createElement('canvas'); aCv.width=aW; aCv.height=aH;
  const aCtx = aCv.getContext('2d', {willReadFrequently:true});
  aCtx.drawImage(img, 0, 0, aW, aH);
  const aPx = aCtx.getImageData(0,0,aW,aH).data;
  const rectA = bboxRect(bbox, aW, aH) || autoROI(aPx, aW, aH);

  /* ---- 阶段 B：在 CUT_MAX_SIDE 尺度上精修 ---- */
  const scale = Math.min(1, CUT_MAX_SIDE/Math.max(sw,sh));
  const w = Math.max(8, Math.round(sw*scale));
  const h = Math.max(8, Math.round(sh*scale));
  const cv = document.createElement('canvas'); cv.width=w; cv.height=h;
  const ctx = cv.getContext('2d', {willReadFrequently:true});
  ctx.drawImage(img, 0, 0, w, h);
  const px = ctx.getImageData(0,0,w,h).data;

  /* ROI 优先级：AI/手动画框（最准）> 阶段 A 的 320 尺度框（按比例放大）> 本尺度显著性 */
  let rect = bboxRect(bbox, w, h);
  if(!rect && rectA){
    const sx = w/aW, sy = h/aH;
    rect = [Math.max(0, Math.round(rectA[0]*sx)), Math.max(0, Math.round(rectA[1]*sy)),
            Math.min(w-1, Math.round(rectA[2]*sx)), Math.min(h-1, Math.round(rectA[3]*sy))];
  }
  if(!rect) rect = autoROI(px, w, h);
  const mx = Math.round(w*0.04), my = Math.round(h*0.04);
  const rx0 = rect? rect[0] : mx, ry0 = rect? rect[1] : my;
  const rx1 = rect? rect[2] : w-1-mx, ry1 = rect? rect[3] : h-1-my;
  const roi = [rx0, ry0, rx1, ry1];
  const rw = Math.max(2, rx1-rx0+1), rh = Math.max(2, ry1-ry0+1);

  /* ---- 1-4. 迭代式前景/背景建模（GrabCut 思路，纯颜色分类 + 连通块）----
     背景样本 = ROI 外圈 + ROI 边缘与核心之间的环带（权重 0.5，那里常含阴影渐变）
     前景样本 = 第 1 轮用核心，之后用上一轮结果 */
  /* 三档跨度拉大（原 -0.45/0/0.35 差别太小）：保守=多留一点、强力=更狠地切背景。
     保守档不低于 -0.45：再宽松就会把成片浅色背景整块判成前景。 */
  const tol = strength==='weak' ? -0.45 : strength==='strong' ? 0.8 : 0;
  const coreBand = new Uint8Array(w*h);        // 深度核心（前景种子）
  const ringBand = new Uint8Array(w*h);        // 核心与 ROI 边缘之间的环带
  {
    const cx0=Math.round(rx0+rw*0.3), cx1=Math.round(rx0+rw*0.7);
    const cy0=Math.round(ry0+rh*0.3), cy1=Math.round(ry0+rh*0.7);
    for(let y=ry0;y<=ry1;y++) for(let x=rx0;x<=rx1;x++){
      const i=y*w+x;
      if(x>=cx0&&x<=cx1&&y>=cy0&&y<=cy1) coreBand[i]=1;
      else ringBand[i]=1;
    }
  }
  let keep = new Uint8Array(w*h), keepArea = 0, coverage = 0, scoreArr = null;
  const fgC = new Float32Array(CUT_BINS), bgC = new Float32Array(CUT_BINS);
  const cstack = new Int32Array(w*h);

  /* 每轮用上一轮结果腐蚀 3px 作前景种子：边界逐轮内收，
     背景色（绿墙 / 垫子）不再被边界像素带进前景样本，成块残留明显减少。 */
  const erode3 = (src) => {
    let cur = src;
    for(let step=0; step<3; step++){
      const nxt = new Uint8Array(w*h);
      for(let y=1;y<h-1;y++) for(let x=1;x<w-1;x++){
        const i=y*w+x;
        if(cur[i] && cur[i-1] && cur[i+1] && cur[i-w] && cur[i+w]) nxt[i]=1;
      }
      cur = nxt;
    }
    return cur;
  };

  for(let iter=0; iter<5; iter++){
    fgC.fill(0); bgC.fill(0);
    let fgN=0, bgN=0;
    const seed = iter===0 ? coreBand : erode3(keep);
    for(let y=0;y<h;y++){
      for(let x=0;x<w;x++){
        const i=y*w+x, p=i*4;
        if(px[p+3] < 16) continue;
        const bin = cutBin(px,p);
        if(seed[i]){ fgC[bin]++; fgN++; }
        else if(x<rx0 || x>rx1 || y<ry0 || y>ry1){ bgC[bin]++; bgN++; }
        else if(ringBand[i]){ bgC[bin]+=0.5; bgN+=0.5; }
      }
    }
    /* 背景样本太少（主体几乎占满画面）→ 退用最外一圈 */
    if(bgN < w*h*0.012){
      bgC.fill(0); bgN = 0;
      const band = Math.max(2, Math.round(Math.min(w,h)*0.07));
      for(let y=0;y<h;y++) for(let x=0;x<w;x++){
        if(x>=band && x<w-band && y>=band && y<h-band) continue;
        const p=(y*w+x)*4;
        if(px[p+3] < 16) continue;
        bgC[cutBin(px,p)]++; bgN++;
      }
    }
    if(fgN < 60 || bgN < 60) break;

    const fgP = smoothProb(fgC, fgN), bgP = smoothProb(bgC, bgN);
    const score = new Float32Array(w*h);
    scoreArr = score;
    for(let i=0,p=0;i<w*h;i++,p+=4){
      if(px[p+3] < 16){ score[i] = -9; continue; }
      const b = ((px[p]>>3)<<10)|((px[p+1]>>3)<<5)|(px[p+2]>>3);
      score[i] = Math.log((fgP[b]+2e-4)/(bgP[b]+2e-4));
    }

    /* 颜色分类 + 连通块过滤（不依赖泛洪连通，过渡色带不再挡路） */
    const label = new Int32Array(w*h).fill(-1);
    const comps = [];
    for(let start=0;start<w*h;start++){
      if(score[start] < tol || label[start]>=0) continue;
      const id = comps.length;
      let top = 0, area = 0, minX=w, minY=h, maxX=0, maxY=0, inCore=false;
      cstack[top++] = start; label[start] = id;
      while(top > 0){
        const j = cstack[--top]; area++;
        const x = j%w, y = (j/w)|0;
        if(x<minX) minX=x; if(x>maxX) maxX=x;
        if(y<minY) minY=y; if(y>maxY) maxY=y;
        if(coreBand[j]) inCore=true;
        if(x>0   && score[j-1]>=tol && label[j-1]<0){ label[j-1]=id; cstack[top++]=j-1; }
        if(x<w-1 && score[j+1]>=tol && label[j+1]<0){ label[j+1]=id; cstack[top++]=j+1; }
        if(y>0   && score[j-w]>=tol && label[j-w]<0){ label[j-w]=id; cstack[top++]=j-w; }
        if(y<h-1 && score[j+w]>=tol && label[j+w]<0){ label[j+w]=id; cstack[top++]=j+w; }
      }
      comps.push({id, area, minX, minY, maxX, maxY, inCore});
    }
    comps.sort((a,b)=>b.area-a.area);
    keep = new Uint8Array(w*h); keepArea = 0;
    if(comps.length){
      const main = comps[0];
      /* 碎块保留距离随分辨率自适应：只有贴着主体的碎块（胡须/衔着的树枝）保留，
         远处碎屑丢弃。用距离场一次算出，避免高分辨率下 R 步膨胀太慢。 */
      const near = new Uint8Array(w*h);
      const R = Math.max(6, Math.min(w,h)*0.012);
      const mSrc = new Uint8Array(w*h);
      for(let i=0;i<w*h;i++) if(label[i]===main.id) mSrc[i]=1;
      const dMain = distTransform(mSrc, w, h);
      for(let i=0;i<w*h;i++) if(dMain[i] <= R) near[i]=1;
      const okIds = new Set([main.id]);
      for(const c of comps){
        if(c.id===main.id) continue;
        if(c.area >= main.area*0.2){ okIds.add(c.id); continue; }
        if(c.area < 40) continue;
        let touch=false;
        for(let y=c.minY;y<=c.maxY&&!touch;y++) for(let x=c.minX;x<=c.maxX;x++){
          if(near[y*w+x] && label[y*w+x]===c.id){ touch=true; break; }
        }
        if(touch) okIds.add(c.id);
      }
      for(let i=0;i<w*h;i++){ if(label[i]>=0 && okIds.has(label[i])){ keep[i]=1; keepArea++; } }
    }
    coverage = keepArea/(w*h);

    /* 孔洞填充：被主体完全包住的小区域填回（大头是颜色误判），大空隙保留透明 */
    if(iter===4 || coverage>0){
      const seen = new Uint8Array(w*h);
      const hstack = new Int32Array(w*h);
      const seeds = [];
      for(let x=rx0;x<=rx1;x++){ seeds.push(x, (ry0)*w+x, (ry1)*w+x); }
      for(let y=ry0;y<=ry1;y++){ seeds.push(y*w+rx0, y*w+rx1); }
      let top=0;
      const pushH=i=>{ if(!keep[i] && !seen[i]){ seen[i]=1; hstack[top++]=i; } };
      for(const i of seeds) pushH(i);
      while(top>0){
        const i=hstack[--top], x=i%w, y=(i/w)|0;
        if(x>0) pushH(i-1);
        if(x<w-1) pushH(i+1);
        if(y>0) pushH(i-w);
        if(y<h-1) pushH(i+w);
      }
      /* 未被访问且非主体的 → 被包住的孔洞 */
      let holePixels=[];
      for(let i=0;i<w*h;i++) if(!keep[i] && !seen[i]) holePixels.push(i);
      if(holePixels.length && holePixels.length < keepArea*0.35){
        for(const i of holePixels){ keep[i]=1; }
        keepArea += holePixels.length;
        coverage = keepArea/(w*h);
      }
    }
  }

  /* ---- 4b. 简化 ICM 平滑（2 轮）：8 邻域标签投票 + 颜色似然 ----
     只对边界像素（8 邻域标签不一致）动手，内部不动。数据项（颜色对数似然）主导、
     平滑项（邻域投票）辅助，专门治爪子/尾巴与垫子那种一小片粘连；
     权重偏保守，避免把细胡须当成噪声抹掉。 */
  if(keepArea > 0){
    const sc0 = scoreArr || new Float32Array(w*h);
    let cur = keep;
    for(let it=0; it<2; it++){
      const nxt = new Uint8Array(cur);
      for(let y=1;y<h-1;y++){
        for(let x=1;x<w-1;x++){
          const i = y*w+x;
          let fgN = 0;
          for(let dy=-1;dy<=1;dy++){
            const row = (y+dy)*w;
            fgN += cur[row+x-1] + cur[row+x] + cur[row+x+1];
          }
          if(fgN >= 9 || fgN <= 0) continue;     /* 含自身：0=全背景，9=全前景 */
          let s = sc0[i];
          if(s > 3) s = 3; else if(s < -3) s = -3;
          const vote = fgN - (9 - fgN);          /* -9..9 */
          const e = 0.7*s + 0.2*vote;
          nxt[i] = e > 0 ? 1 : 0;
        }
      }
      cur = nxt;
    }
    let n = 0;
    for(let i=0;i<w*h;i++) if(cur[i]) n++;
    keep = cur; keepArea = n; coverage = n/(w*h);
  }

  /* ---- 5. 判断是否抠成功；失败时退回“圆角柔和框”，不硬留背景 ---- */
  const ok = coverage > 0.008 && coverage < 0.93;
  if(!ok){
    return softFallback(img, roi, w, h);
  }

  /* ---- 6. 软边 alpha：距离场做出 ~1.5px 过渡带，再按颜色置信度微调（毛边更自然） ---- */
  const inside = new Uint8Array(w*h), outside = new Uint8Array(w*h);
  for(let i=0;i<w*h;i++){ if(keep[i]) inside[i]=1; else outside[i]=1; }
  const dIn  = distTransform(outside, w, h);   // 前景像素 → 最近背景的距离
  const dOut = distTransform(inside,  w, h);   // 背景像素 → 最近前景的距离
  const alpha = new Uint8Array(w*h);
  const sc = scoreArr || new Float32Array(w*h);
  for(let i=0;i<w*h;i++){
    const sd = keep[i] ? (dIn[i]-0.35) : -(dOut[i]-0.35);
    /* 过渡带宽 4px（原来约 1.5px）：边缘更连续，锯齿与硬切感明显减少 */
    let a = sd >= 2 ? 1 : (sd <= -2 ? 0 : (sd+2)/4);
    if(a > 0.03 && a < 0.99){
      a *= 0.55 + 0.45*Math.max(0, Math.min(1, (sc[i]+0.45)/1.25));
    }
    alpha[i] = Math.round(a*255);
  }
  const soft = blurAlpha(alpha, w, h, 2);

  /* ---- 6a. unknown 带 + 局部 matting（简化 color line）----
     边界 ±6px 的环带里不直接把像素判成 0/1，而是用「局部前景代表色 → 局部背景代表色」
     做颜色投影：C = a·F + (1-a)·B  ⇒  a = ((C-B)·(F-B)) / |F-B|²。
     毛发、胡须、半透明边缘因此能保留中间 alpha，不再被硬切成锯齿。
     前景/背景代表色取 8px 窗口内的「确信像素」（离边界 >3px），避免被过渡色带坏。 */
  {
    const BAND = 6, HALF = 8;
    const sureFg = new Uint8Array(w*h), sureBg = new Uint8Array(w*h);
    for(let i=0;i<w*h;i++){
      if(keep[i] && dIn[i] > 3) sureFg[i] = 1;
      else if(!keep[i] && dOut[i] > 3) sureBg[i] = 1;
    }
    const mAlpha = new Uint8Array(soft);
    for(let y=0;y<h;y++){
      for(let x=0;x<w;x++){
        const i = y*w+x;
        const fgSide = keep[i] && dIn[i] <= BAND;
        const bgSide = !keep[i] && dOut[i] <= BAND;
        if(!fgSide && !bgSide) continue;
        let fr=0,fgc=0,fb=0,fn=0, br=0,bgc=0,bb=0,bn=0;
        const x0 = Math.max(0, x-HALF), x1 = Math.min(w-1, x+HALF);
        const y0 = Math.max(0, y-HALF), y1 = Math.min(h-1, y+HALF);
        for(let yy=y0; yy<=y1; yy+=2){
          for(let xx=x0; xx<=x1; xx+=2){
            const j = yy*w+xx, q = j*4;
            if(px[q+3] < 16) continue;
            if(sureFg[j]){ fr+=px[q]; fgc+=px[q+1]; fb+=px[q+2]; fn++; }
            else if(sureBg[j]){ br+=px[q]; bgc+=px[q+1]; bb+=px[q+2]; bn++; }
          }
        }
        if(fn < 3 || bn < 3) continue;
        fr/=fn; fgc/=fn; fb/=fn; br/=bn; bgc/=bn; bb/=bn;
        const dr = fr-br, dg = fgc-bgc, db = fb-bb;
        const den = dr*dr + dg*dg + db*db;
        if(den < 1200) continue;               /* 前景/背景太接近，投影不可靠 → 保留软边 */
        const q = i*4;
        const aCol = ((px[q]-br)*dr + (px[q+1]-bgc)*dg + (px[q+2]-bb)*db) / den;
        const ac = aCol < 0 ? 0 : (aCol > 1 ? 1 : aCol);
        /* 与距离场软边融合：带内以颜色投影为主，但只在原软边附近微调。
           前景侧允许变透明；背景侧最多抬高一点点——纯背景像素不能被凭空
           抬成前景，否则会变成碎块并带来白边。 */
        const base = soft[i]/255;
        let mix = base*0.3 + ac*0.7;
        if(fgSide) mix = Math.max(mix, base*0.55);
        else if(bgSide) mix = Math.min(mix, base*0.62 + 0.10);
        mAlpha[i] = Math.round(mix*255);
      }
    }
    const mSm = blurAlpha(mAlpha, w, h, 1);    /* 抹掉投影的孤立噪点 */
    soft.set(mSm);
  }

  /* ---- 6b. 边缘去污：反解半透明像素的前景色，贴到别的底色不再泛白边 ---- */
  const fpx = new Uint8ClampedArray(px);
  for(let y=4;y<h-4;y++) for(let x=4;x<w-4;x++){
    const i=y*w+x, a=soft[i];
    if(a < 40 || a > 246) continue;   /* 太透明的像素反解会放大噪点，直接跳过 */
    let br=0,bg=0,bb=0,n=0;
    for(let dy=-4;dy<=4;dy++) for(let dx=-4;dx<=4;dx++){
      if(!dx && !dy) continue;
      const j=(y+dy)*w+(x+dx);
      if(soft[j] >= 18) continue;
      const p=j*4; br+=px[p]; bg+=px[p+1]; bb+=px[p+2]; n++;
    }
    if(!n) continue;
    br/=n; bg/=n; bb/=n;
    const af=a/255, p=i*4;
    const fix=(c,b)=>{ const v=(c-(1-af)*b)/af; return v<0?0:(v>255?255:v); };
    fpx[p]=fix(px[p],br); fpx[p+1]=fix(px[p+1],bg); fpx[p+2]=fix(px[p+2],bb);
  }

  /* ---- 7. 裁掉空白，输出透明 PNG ---- */
  let minX=w, minY=h, maxX=-1, maxY=-1;
  for(let y=0;y<h;y++) for(let x=0;x<w;x++){
    if(soft[y*w+x] > 6){
      if(x<minX) minX=x; if(x>maxX) maxX=x;
      if(y<minY) minY=y; if(y>maxY) maxY=y;
    }
  }
  if(maxX < 0){ return softFallback(img, roi, w, h); }
  const pad = Math.round(Math.max(maxX-minX, maxY-minY)*0.04);
  const cx0 = Math.max(0, minX-pad), cy0 = Math.max(0, minY-pad);
  const cx1 = Math.min(w-1, maxX+pad), cy1 = Math.min(h-1, maxY+pad);
  const outW = cx1-cx0+1, outH = cy1-cy0+1;

  const out = document.createElement('canvas');
  out.width = outW; out.height = outH;
  const octx = out.getContext('2d');
  const oid = octx.createImageData(outW, outH);
  const od = oid.data;
  for(let y=0;y<outH;y++){
    for(let x=0;x<outW;x++){
      const si = (y+cy0)*w + (x+cx0);
      const di = (y*outW + x)*4;
      od[di]   = fpx[si*4];
      od[di+1] = fpx[si*4+1];
      od[di+2] = fpx[si*4+2];
      od[di+3] = soft[si];
    }
  }
  octx.putImageData(oid, 0, 0);
  const blob = await canvasToBlob(out);
  if(!blob) throw new Error('导出失败');
  return { blob, url:URL.createObjectURL(blob), muted:false, coverage };
}

/* 抠不出干净轮廓时，用主体框做圆角+柔边（比硬切一块背景好看） */
async function softFallback(img, rect, w, h){
  const x0 = rect?rect[0]:0, y0 = rect?rect[1]:0;
  const x1 = rect?rect[2]:w-1, y1 = rect?rect[3]:h-1;
  const bw = x1-x0+1, bh = y1-y0+1;
  const cv = document.createElement('canvas'); cv.width=bw; cv.height=bh;
  const ctx = cv.getContext('2d');
  ctx.drawImage(img, x0*(img.width||img.naturalWidth)/w, y0*(img.height||img.naturalHeight)/h,
    bw*(img.width||img.naturalWidth)/w, bh*(img.height||img.naturalHeight)/h, 0, 0, bw, bh);
  const out = document.createElement('canvas'); out.width=bw; out.height=bh;
  const octx = out.getContext('2d');
  const r = Math.round(Math.min(bw,bh)*0.18);
  octx.save();
  octx.beginPath();
  if(octx.roundRect) octx.roundRect(0,0,bw,bh,r); else octx.rect(0,0,bw,bh);
  octx.clip();
  octx.drawImage(cv,0,0);
  octx.restore();
  /* 四周柔化 8px，避免硬边 */
  const feather = Math.max(4, Math.round(Math.min(bw,bh)*0.05));
  const grd = octx.createLinearGradient(0,0,0,feather);
  octx.globalCompositeOperation = 'destination-out';
  const fade = (x,y,wd,ht,horizontal)=>{
    const g = horizontal ? octx.createLinearGradient(x,y,x+wd,y) : octx.createLinearGradient(x,y,x,y+ht);
    g.addColorStop(0,'rgba(0,0,0,1)'); g.addColorStop(1,'rgba(0,0,0,0)');
    octx.fillStyle = g; octx.fillRect(x,y,wd,ht);
  };
  fade(0,0,bw,feather,false);
  fade(0,bh-feather,bw,feather,false);
  fade(0,0,feather,bh,true);
  fade(bw-feather,0,feather,bh,true);
  octx.globalCompositeOperation = 'source-over';
  const blob = await canvasToBlob(out);
  return { blob, url:URL.createObjectURL(blob), muted:true, coverage:1 };
}


async function prepareCutout(strength='auto'){
  if(!scanCtx.dataURL) return null;
  try{
    const img = await loadImage(scanCtx.dataURL);
    /* 框选优先级：用户在扫描页手拖的框 > AI 识别框 > 自动显著性 */
    const bbox = scanCtx.userBBox || (scanCtx.ai && scanCtx.ai.bbox) || null;
    const c = await cutoutFromImage(img, strength, bbox);
    scanCtx.cutoutBlob = c.blob;
    scanCtx.cutoutURL = c.url;
    scanCtx.cutoutMuted = !!c.muted;
    scanCtx.cutStrength = strength;
    return c;
  }catch(e){
    console.warn('抠图失败', e);
    scanCtx.cutoutBlob = null;
    scanCtx.cutoutURL = null;
    return null;
  }
}

/* ---------- 生成卡片 ---------- */
async function rescanCut(strength){
  const img = document.getElementById('scanCutImg');
  if(img) img.style.opacity='.4';
  const c = await prepareCutout(strength);
  const el = document.getElementById('scanCutImg');
  if(el){ el.style.opacity='1'; if(c) el.src = c.url; }
  toast(c && !c.muted ? '抠图完成 ✅' : (c?'背景较复杂，已用柔边兜底，可点「精修边缘」手修':'抠图失败'));
}
/* 扫描流程里的精修：保存后直接应用到当前这次收服 */
async function editScanCut(){
  if(!scanCtx.dataURL) return toast('请先选择照片');
  if(!scanCtx.cutoutBlob){
    const c = await prepareCutout();
    if(!c) return toast('自动抠图失败，请换一张照片');
  }
  await openRetouch({
    title:'✂️ 精修 · 即将收服',
    blob: scanCtx.cutoutBlob,
    photoURL: scanCtx.dataURL,
    bbox: scanCtx.userBBox || (scanCtx.ai && scanCtx.ai.bbox) || null,
    onSave: async (b)=>{
      scanCtx.cutoutBlob = b;
      scanCtx.cutoutURL = URL.createObjectURL(b);
      scanCtx.cutoutMuted = false;
      const img = document.getElementById('scanCutImg');
      if(img) img.src = scanCtx.cutoutURL;
      toast('已应用到本次收服 ✅');
    }
  });
}
function openScanForm(tip){
  const step1 = document.getElementById('scanStep1');
  const step2 = document.getElementById('scanStep2');
  if(step1) step1.style.display = 'none';
  step2.style.display = 'block';
  step2.innerHTML = `
    <div class="notice">${tip || '🤖 已自动抠图，取个名字就能收服'}</div>
    <div class="cutbox petcard">${scanCtx.dataURL?`<img id="scanCutBg" class="mini-bg" src="${scanCtx.dataURL}" alt="">`:''}<img id="scanCutImg" src="${scanCtx.cutoutURL || scanCtx.dataURL || ''}" alt="抠图预览"></div>
    <div class="tiny" style="text-align:left;margin-top:6px">↑ 卡面预览：主体会像图鉴卡一样浮在原图上${scanCtx.cutoutMuted?' · 这张背景较复杂，点下面「精修边缘」用笔刷或框选主体再处理一次':''}</div>
    ${scanCtx.dataURL?`<div class="grid3" style="margin-top:8px">
      <button class="btn sec sm" onclick="rescanCut('weak')">保守抠</button>
      <button class="btn sec sm" onclick="rescanCut('auto')">标准抠</button>
      <button class="btn sec sm" onclick="rescanCut('strong')">强力抠</button>
    </div>
    <button class="btn sec sm" style="width:100%;margin-top:8px" onclick="editScanCut()">✂️ 精修边缘（放大笔刷 / 框选主体）</button>`:''}
    <label class="fl">精灵名称（你来命名！）</label>
    <input id="scName" placeholder="给它起个名字，比如：大橘队长" maxlength="12" onkeydown="if(event.key==='Enter')saveEntry()">
    <div class="tiny" style="text-align:left;margin-top:6px">只记录名字和这张照片，其他内容都不再自动生成</div>
    <label class="fl" style="display:flex;align-items:center;gap:8px;font-size:14px;color:var(--ink)">
      <input type="checkbox" id="scGeo" checked style="width:auto"> 📍 同时在地图标记遭遇地点（使用当前位置）
    </label>
    <button class="btn" style="margin-top:14px" id="scSave" onclick="saveEntry()">Pokéball 收服！</button>`;
  document.getElementById('scName').focus();
}

async function saveEntry(){
  const name = document.getElementById('scName').value.trim();
  if(!name) return toast('给它起个名字吧！');
  const geo = document.getElementById('scGeo').checked;
  const row = {
    name,
    ai_bbox: scanCtx.ai ? scanCtx.ai.bbox || null : null,
    pet: { affinity:8, hunger:70, mood:70, lastAt:Date.now() }
  };
  busy(document.getElementById('scSave'), true, '收服中…');
  try{
    if(scanCtx.file) row.photo_path = await uploadFile(scanCtx.file, 'pokedex');
    else row.photo_path = PAW_PLACEHOLDER;
    if(scanCtx.cutoutBlob){
      row.cutout_path = await uploadFile(new File([scanCtx.cutoutBlob], 'cutout.png', {type:'image/png'}), 'cutout');
    }
    if(geo){
      const pos = await new Promise(res=>navigator.geolocation.getCurrentPosition(
        p=>res({lat:p.coords.latitude, lng:p.coords.longitude}), ()=>res(null), {timeout:6000}));
      if(pos){ row.lat = pos.lat; row.lng = pos.lng; }
    }
    const { data, error } = await dbf('pokedex').insert(row).select();
    if(error) throw error;
    toast(`🎉 收服成功！${name} 已加入图鉴`);
    closeModal(); loadPokedex();
    if(data && data[0]){
      ensureCardFace(data[0]).catch(()=>{});   /* 后台画卡面 */
      if(row.lat) setTimeout(()=>showCard(data[0].id), 300);
      else{
        /* 定位被拒绝/失败 → 手动在地图上点一下，别让遭遇地点缺席 */
        toast('未获取到定位，请在地图上标记遇到它的位置 📍');
        setTimeout(()=>openGeoPicker(data[0].id), 400);
      }
    }
  }catch(e){
    toast('收服失败：'+(e.message||e));
    busy(document.getElementById('scSave'), false);
  }
}

/* ---------- 虚拟动物互动 ---------- */
const PET_ACTS = {
  feed: { label:'🍖 喂食', lines:['好吃！','再来一口～','嚼嚼嚼…','这个味道我喜欢'] },
  pet:  { label:'🤚 摸摸', lines:['呼噜呼噜…','好舒服～','再摸摸头','眼睛都眯起来了'] },
  play: { label:'🎾 玩耍', lines:['接住！','再来一次！','好玩好玩','看我跳得多高'] }
};
const PET_IDLE = ['？','盯着你看…','打了个哈欠','歪了歪头','尾巴扫了一下'];

function petOf(d){
  const now = Date.now();
  d.pet = Object.assign({ affinity:8, hunger:70, mood:70, lastAt:now }, d.pet || {});
  const hrs = (now - (d.pet.lastAt || now)) / 3600000;
  if(hrs > 0.5){
    d.pet.hunger = Math.max(0, Math.round(d.pet.hunger - hrs*3));
    d.pet.mood = Math.max(0, Math.round(d.pet.mood - hrs*2));
    d.pet.lastAt = now;
  }
  return d.pet;
}
function petLevel(p){ return Math.max(1, 1 + Math.floor((p.affinity||0)/20)); }
function petBar(label, val, color){
  return `<div class="pet-stat"><span class="lb">${label}</span><div class="bar"><i id="pb_${label}" style="width:${Math.max(0,Math.min(100,val))}%;background:${color}"></i></div></div>`;
}
function petStageHTML(d){
  const p = petOf(d);
  const pop = !!d.cutout_path;
  const bg = d.photo_path ? `<img class="stage-photo" data-media="${esc(d.photo_path)}" alt="">` : '';
  const main = pop
    ? `<img class="cut-pop" data-media="${esc(d.cutout_path)}" alt="${esc(d.name)}">`
    : d.photo_path
      ? `<img class="cut-photo" data-media="${esc(d.photo_path)}" alt="${esc(d.name)}">`
      : `<div class="paw">🐾</div>`;
  return `
    <div class="pet-stage${pop?' pop':''}" id="petStage" onclick="petTap(${d.id})">
      <div class="stage-bg">${bg}<div class="stage-dim"></div></div>
      <div class="pet-bubble" id="petBubble">…</div>
      ${main}
      <div id="petLv" style="position:absolute;left:10px;top:8px;font-size:11px;font-weight:700;color:#7a4a1f;background:#ffffffaa;border-radius:8px;padding:3px 7px;z-index:3">Lv.${petLevel(p)} · 亲密度 ${p.affinity}</div>
    </div>
    <div class="pet-acts">
      ${Object.entries(PET_ACTS).map(([k,v])=>`<button onclick="event.stopPropagation();petAction(${d.id},'${k}')">${v.label}</button>`).join('')}
    </div>
    <div id="petStats">
      ${petBar('亲密度', p.affinity, '#f472b6')}
      ${petBar('饱食度', p.hunger, '#f59e0b')}
      ${petBar('心情', p.mood, '#22c55e')}
    </div>`;
}
function showPetBubble(text){
  const b = document.getElementById('petBubble');
  if(!b) return;
  b.textContent = text;
  b.classList.add('on');
  clearTimeout(b._t);
  b._t = setTimeout(()=>b.classList.remove('on'), 1800);
}
function heartBurst(){
  const stage = document.getElementById('petStage');
  if(!stage) return;
  for(let i=0;i<3;i++){
    const h = document.createElement('span');
    h.className = 'heart';
    h.textContent = ['❤️','✨','💛'][i%3];
    h.style.left = (35 + Math.random()*30) + '%';
    h.style.top = '55%';
    h.style.animationDelay = (i*0.08)+'s';
    stage.appendChild(h);
    setTimeout(()=>h.remove(), 1400);
  }
}
function petTap(id){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  const p = petOf(d);
  p.mood = Math.min(100, p.mood + 1);
  p.affinity += 1;
  p.lastAt = Date.now();
  showPetBubble(PET_IDLE[Math.floor(Math.random()*PET_IDLE.length)]);
  heartBurst();
  updatePetBars(d);
  dbf('pokedex').update({ pet:p }).eq('id', id).select().catch(()=>{});
}
async function petAction(id, kind){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  const p = petOf(d);
  const act = PET_ACTS[kind]; if(!act) return;
  if(kind==='feed'){ p.hunger = Math.min(100, p.hunger+18); p.mood = Math.min(100, p.mood+6); p.affinity += 2; }
  if(kind==='pet'){ p.mood = Math.min(100, p.mood+10); p.affinity += 3; }
  if(kind==='play'){ p.mood = Math.min(100, p.mood+14); p.hunger = Math.max(0, p.hunger-8); p.affinity += 4; }
  p.lastAt = Date.now();
  showPetBubble(act.lines[Math.floor(Math.random()*act.lines.length)]);
  heartBurst();
  const stage = document.getElementById('petStage');
  if(stage){ stage.classList.add('bounce'); setTimeout(()=>stage.classList.remove('bounce'), 650); }
  updatePetBars(d);
  await dbf('pokedex').update({ pet:p }).eq('id', id).select().catch(()=>{});
}
function updatePetBars(d){
  const p = petOf(d);
  [['亲密度',p.affinity],['饱食度',p.hunger],['心情',p.mood]].forEach(([k,v])=>{
    const el = document.getElementById('pb_'+k);
    if(el) el.style.width = Math.max(0, Math.min(100, v)) + '%';
  });
  const lv = document.getElementById('petLv');
  if(lv) lv.textContent = `Lv.${petLevel(p)} · 亲密度 ${p.affinity}`;
}

/* ---------- 抠图保存 / 重新抠图 ---------- */
async function saveCutout(id){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  if(!d.cutout_path) return toast('还没有抠图，先生成一次');
  try{
    const url = await mediaURL(d.cutout_path);
    const a = document.createElement('a');
    a.href = url;
    a.download = `${d.name}-抠图.png`;
    document.body.appendChild(a); a.click(); a.remove();
    toast('已保存透明 PNG 🖼️');
  }catch(e){ toast('保存失败：'+(e.message||e)); }
}
function openRecut(id){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  if(!d.photo_path && !d.cutout_path) return toast('这只精灵没有图片');
  (async()=>{
    let blob = null, photoURL = null;
    try{
      if(d.photo_path) photoURL = coverSrc(await mediaURL(d.photo_path));
      if(d.cutout_path) blob = await (await fetch(coverSrc(await mediaURL(d.cutout_path)))).blob();
      if(!blob){
        if(!photoURL) throw new Error('缺少原图');
        const img = await loadImage(photoURL);
        blob = (await cutoutFromImage(img, 'auto', d.ai_bbox)).blob;
      }
    }catch(e){ return toast('图片读取失败：'+(e.message||e)); }
    await openRetouch({
      title:'✂️ 修图 · '+d.name, blob, photoURL, bbox:d.ai_bbox,
      onSave: async (b)=>{
        const path = await uploadFile(new File([b], 'cutout.png', {type:'image/png'}), 'cutout');
        await dbf('pokedex').update({ cutout_path:path }).eq('id', d.id).select();
        d.cutout_path = path;
        toast('已保存抠图 ✅ 正在重画卡面…');
        await ensureCardFace(d, true);   /* 抠图变了 → 卡面重画 */
        await loadPokedex(true);
        showCard(d.id);
      }
    });
  })();
}
/* ================= 卡面合成（水彩插画背景 + 主体破框 + 名字牌） ================= */
const CARD_W = 750, CARD_H = 1050;

function rr(ctx,x,y,w,h,r){
  ctx.beginPath();
  ctx.moveTo(x+r,y); ctx.arcTo(x+w,y,x+w,y+h,r); ctx.arcTo(x+w,y+h,x,y+h,r);
  ctx.arcTo(x,y+h,x,y,r); ctx.arcTo(x,y,x+w,y,r); ctx.closePath();
}

/* 照片 → 水彩插画风：柔焦 + 色块量化 + 纸纹 + 暖光暗角 */
function paintWatercolor(ctx, img, x, y, w, h){
  const t = document.createElement('canvas');
  t.width = Math.max(2, Math.round(w*0.5)); t.height = Math.max(2, Math.round(h*0.5));
  const tc = t.getContext('2d');
  tc.filter = 'blur(2px) saturate(1.4) brightness(1.1) contrast(0.9)';
  tc.drawImage(img, 0, 0, t.width, t.height);
  const id = tc.getImageData(0,0,t.width,t.height), px = id.data, step = 22;
  for(let i=0;i<px.length;i+=4){
    px[i]   = Math.round(px[i]/step)*step;
    px[i+1] = Math.round(px[i+1]/step)*step;
    px[i+2] = Math.round(px[i+2]/step)*step;
  }
  tc.putImageData(id,0,0);
  ctx.save();
  ctx.imageSmoothingEnabled = true;
  ctx.drawImage(t, x, y, w, h);
  /* 纸纹 */
  const n = document.createElement('canvas'); n.width = 140; n.height = 140;
  const nc = n.getContext('2d'), nd = nc.createImageData(140,140);
  for(let i=0;i<nd.data.length;i+=4){
    const v = 195 + Math.random()*60;
    nd.data[i]=v; nd.data[i+1]=v-6; nd.data[i+2]=v-18; nd.data[i+3]=13;
  }
  nc.putImageData(nd,0,0);
  ctx.fillStyle = ctx.createPattern(n,'repeat'); ctx.fillRect(x,y,w,h);
  /* 暖光 + 暗角 */
  const g = ctx.createRadialGradient(x+w/2, y+h*0.32, 24, x+w/2, y+h*0.45, w*0.78);
  g.addColorStop(0,'rgba(255,242,204,0.22)'); g.addColorStop(1,'rgba(115,78,30,0.20)');
  ctx.fillStyle = g; ctx.fillRect(x,y,w,h);
  ctx.restore();
}

/* 主体抠图 + 白色柔边（先白晕描边再画本体） */
function drawCutoutPop(ctx, img, cx, bottomY, maxH, maxW){
  const s = Math.min(maxH/img.height, maxW/img.width);
  const w = img.width*s, h = img.height*s;
  const x = cx - w/2, y = bottomY - h;
  ctx.save();
  ctx.shadowColor = 'rgba(255,255,255,0.95)'; ctx.shadowBlur = 7;
  for(let i=0;i<2;i++) ctx.drawImage(img, x, y, w, h);
  ctx.shadowColor = 'rgba(90,50,10,0.35)'; ctx.shadowBlur = 18; ctx.shadowOffsetY = 10;
  ctx.drawImage(img, x, y, w, h);
  ctx.restore();
  return {x, y, w, h};
}

/* 斜纹底（记录区） */
function paintHatch(ctx, x, y, w, h){
  ctx.save();
  rr(ctx,x,y,w,h,16); ctx.clip();
  ctx.fillStyle = '#f6efdd'; ctx.fillRect(x,y,w,h);
  ctx.strokeStyle = 'rgba(190,160,110,0.28)'; ctx.lineWidth = 7;
  for(let i=-h;i<w+h;i+=26){
    ctx.beginPath(); ctx.moveTo(x+i,y+h+8); ctx.lineTo(x+i+h+16,y-8); ctx.stroke();
  }
  ctx.restore();
  ctx.save(); rr(ctx,x,y,w,h,16);
  ctx.strokeStyle = '#3a3428'; ctx.lineWidth = 2.5; ctx.stroke(); ctx.restore();
}

async function makeCardFace(d){
  if(!d.photo_path) return null;
  const photo = await loadImage(coverSrc(await mediaURL(d.photo_path)));
  let cut = null;
  try{ if(d.cutout_path) cut = await loadImage(coverSrc(await mediaURL(d.cutout_path))); }catch(e){}
  const cv = document.createElement('canvas'); cv.width = CARD_W; cv.height = CARD_H;
  const ctx = cv.getContext('2d');
  const ink = '#3a3428';

  /* 卡底 */
  rr(ctx,0,0,CARD_W,CARD_H,30); ctx.fillStyle='#fbf6ea'; ctx.fill();
  rr(ctx,14,14,CARD_W-28,CARD_H-28,22);
  ctx.strokeStyle = ink; ctx.lineWidth = 1.6; ctx.setLineDash([2,7]); ctx.stroke(); ctx.setLineDash([]);

  /* 头图：水彩背景 + 主体破框 */
  const HX=44, HY=44, HW=CARD_W-88, HH=560;
  ctx.save(); rr(ctx,HX,HY,HW,HH,18); ctx.clip();
  paintWatercolor(ctx, photo, HX, HY, HW, HH);
  ctx.restore();
  rr(ctx,HX,HY,HW,HH,18); ctx.strokeStyle = ink; ctx.lineWidth = 2.5; ctx.stroke();
  if(cut){
    drawCutoutPop(ctx, cut, HX+HW/2, HY+HH-8, HH*0.98, HW*0.86);
  }else{
    ctx.save(); rr(ctx,HX+10,HY+10,HW-20,HH-20,12); ctx.clip();
    ctx.drawImage(photo, HX, HY, HW, HH); ctx.restore();
  }

  /* 名字牌（手写感，压在头图下缘） */
  const name = (d.name||'神秘生物').slice(0,12);
  ctx.font = "bold 44px 'KaiTi','Kaiti SC','STKaiti',serif";
  const nw = ctx.measureText(name).width;
  const pbW = nw + 92, pbH = 64, pbX = CARD_W/2 - pbW/2, pbY = HY + HH - 34;
  rr(ctx, pbX, pbY, pbW, pbH, 12);
  ctx.fillStyle = '#fffdf4'; ctx.fill();
  ctx.strokeStyle = ink; ctx.lineWidth = 2.5; ctx.stroke();
  ctx.fillStyle = ink; ctx.textAlign='center'; ctx.textBaseline='middle';
  ctx.fillText(name, CARD_W/2 - 10, pbY + pbH/2 + 2);
  ctx.font = '26px sans-serif';
  ctx.fillText('🐾', pbX + pbW - 30, pbY + pbH/2 + 2);

  /* 遭遇记录（只保留事实信息，不再有任何自动生成的属性） */
  let y = pbY + pbH + 26;
  ctx.fillStyle = '#e07a2f'; rr(ctx, 52, y+4, 7, 30, 3); ctx.fill();
  ctx.fillStyle = ink; ctx.textAlign='left'; ctx.textBaseline='alphabetic';
  ctx.font = "bold 30px 'KaiTi','Kaiti SC','STKaiti',serif";
  ctx.fillText('遭遇记录', 70, y + 30);
  y += 52;

  paintHatch(ctx, 44, y, CARD_W-88, 250);
  const inX = 76, inR = CARD_W - 76;
  const dt = new Date(d.created_at || Date.now());
  const pad2 = n => String(n).padStart(2,'0');
  const dateStr = `${dt.getFullYear()}.${pad2(dt.getMonth()+1)}.${pad2(dt.getDate())}`;
  const timeStr = `${pad2(dt.getHours())}:${pad2(dt.getMinutes())}`;
  const geoStr = d.lat ? `${(+d.lat).toFixed(2)}, ${(+d.lng).toFixed(2)}` : '尚未标记';

  const recRow = (rowY, emoji, label, value)=>{
    ctx.textAlign='left'; ctx.textBaseline='alphabetic';
    ctx.font = '24px sans-serif'; ctx.fillStyle = '#6b6250';
    ctx.fillText(emoji, inX, rowY);
    ctx.font = 'bold 20px "PingFang SC","Microsoft YaHei",sans-serif';
    ctx.fillText(label, inX + 46, rowY);
    ctx.font = 'bold 27px "PingFang SC","Microsoft YaHei",sans-serif';
    ctx.fillStyle = ink; ctx.textAlign='right';
    ctx.fillText(value, inR, rowY);
    ctx.textAlign='left';
  };
  recRow(y + 92, '📅', '收服时间', `${dateStr}  ${timeStr}`);
  /* 虚线分隔 */
  ctx.beginPath(); ctx.moveTo(inX, y + 128); ctx.lineTo(inR, y + 128);
  ctx.strokeStyle = 'rgba(58,52,40,.28)'; ctx.lineWidth = 1.6;
  ctx.setLineDash([4,7]); ctx.stroke(); ctx.setLineDash([]);
  recRow(y + 188, '📍', '遭遇地点', geoStr);

  /* 底部小字 */
  ctx.font = '16px "PingFang SC","Microsoft YaHei",sans-serif'; ctx.fillStyle = '#8a8070';
  ctx.textAlign='center';
  ctx.fillText('🐾 现实版宝可梦 · 我的图鉴', CARD_W/2, CARD_H - 30);
  ctx.textAlign='left';
  return await canvasToBlob(cv);
}

/* 生成并保存卡面；force=true 时强制重画 */
async function ensureCardFace(d, force){
  try{
    if(!force && d.card_path) return d.card_path;
    const blob = await makeCardFace(d);
    if(!blob) return null;
    const path = await uploadFile(new File([blob], 'card.png', {type:'image/png'}), 'card');
    d.card_path = path;
    dbf('pokedex').update({ card_path: path }).eq('id', d.id).select().catch(()=>{});
    return path;
  }catch(e){ console.warn('卡面生成失败', e); return null; }
}

/* ================= 修图工作台（擦除 / 恢复 / 撤销 / 缩放 / 框选重抠） ================= */
let ED = null;
let _edScratch = null;
const ED_PASSES = [[1,1],[0.72,0.55],[0.46,0.3]];

function edEl(id){ return document.getElementById(id); }
function edMsg(txt){
  const s = edEl('edStage'); if(!s) return;
  let m = edEl('edLoading');
  if(!m){ m = document.createElement('div'); m.className='ed-loading'; m.id='edLoading'; s.appendChild(m); }
  m.textContent = txt || '';
  m.style.display = txt ? 'flex' : 'none';
}
function edScratch(w,h){
  if(!_edScratch) _edScratch = document.createElement('canvas');
  if(_edScratch.width!==w || _edScratch.height!==h){ _edScratch.width=w; _edScratch.height=h; }
  return _edScratch;
}

async function openRetouch(opts){
  const old = edEl('edMask'); if(old) old.remove();
  const mask = document.createElement('div');
  mask.className = 'ed-mask'; mask.id = 'edMask';
  mask.innerHTML = `
    <div class="ed-head">
      <b>${esc(opts.title || '✂️ 修图')}</b>
      <button class="x2" onclick="edClose()">✕</button>
    </div>
    <div class="ed-stage" id="edStage"><canvas id="edCanvas"></canvas></div>
    <div class="ed-bar">
      <div class="ed-tools">
        <button class="ed-t on" id="edTErase" onclick="edTool('erase')">🧽 擦除</button>
        <button class="ed-t" id="edTRestore" onclick="edTool('restore')">🖌 恢复</button>
        <button class="ed-t" id="edTMove" onclick="edTool('move')">✋ 移动</button>
        <button class="ed-t" onclick="edUndo()">↶ 撤销</button>
        <button class="ed-t" onclick="edReset()">🗑 重来</button>
        <button class="ed-t" onclick="edTighten()">✂️ 自动修边</button>
        ${opts.photoURL ? '<button class="ed-t" onclick="edBBox()">🎯 框选主体</button>' : ''}
      </div>
      <div class="ed-tools" style="margin-top:6px;align-items:center">
        <button class="ed-t" onclick="edZoom(-1)">🔍 缩小</button>
        <span class="ed-chip" id="edZoomTxt">100%</span>
        <button class="ed-t" onclick="edZoom(1)">🔍 放大</button>
        <span class="ed-chip" id="edStrokeTxt">0 笔</span>
        <button class="ed-t" onclick="edRecut('weak')">轻抠</button>
        <button class="ed-t" onclick="edRecut('auto')">标准抠</button>
        <button class="ed-t" onclick="edRecut('strong')">强抠</button>
      </div>
      <div class="ed-tools" style="margin-top:6px;align-items:center">
        <button class="ed-t" onclick="edMorph('shrink')">➖ 收缩</button>
        <button class="ed-t" onclick="edMorph('grow')">➕ 膨胀</button>
        <button class="ed-t" onclick="edSmooth()">🌊 平滑边缘</button>
        <span class="ed-chip" style="margin-left:auto">半径 <b id="edMorphTxt">2</b>px</span>
        <input type="range" min="1" max="5" step="1" value="2" style="flex:none;width:92px;padding:0;border:none;background:none" oninput="edMorphR(this.value)">
      </div>
      <div style="display:flex;align-items:center;gap:10px;margin-top:10px">
        <span class="sub" style="flex:none">笔刷 <b id="edSizeTxt">34</b>px</span>
        <input type="range" min="4" max="90" step="2" value="34" style="flex:1;padding:0;border:none;background:none" oninput="edSize(this.value)">
      </div>
      <div class="grid2" style="margin-top:10px">
        <button class="btn" id="edSaveBtn" onclick="edSave()">💾 保存</button>
        <button class="btn sec" onclick="edDownload()">⬇ 下载 PNG</button>
      </div>
      <div class="tiny" style="margin-top:8px">按住拖动修边 · 放大后用「移动」平移 · 松手后仍可撤销</div>
    </div>`;
  document.body.appendChild(mask);
  const cur = document.createElement('div');
  cur.className = 'ed-cursor'; cur.id = 'edCursor';
  document.body.appendChild(cur);

  ED = { baseBmp:null, origBmp:null, photoBmp:null, strokes:[], tool:'erase', size:34,
         zoom:1, cv:null, ctx:null, drawing:false, cur:null, pan:null,
         mode:'brush', bbox:opts.bbox||null, rectDrag:null, morphR:2, onSave:opts.onSave, photoURL:opts.photoURL };
  const cv = edEl('edCanvas');
  ED.cv = cv; ED.ctx = cv.getContext('2d');
  cv.addEventListener('pointerdown', edDown);
  cv.addEventListener('pointermove', edMove);
  cv.addEventListener('pointerup', edUp);
  cv.addEventListener('pointercancel', edUp);
  cv.addEventListener('pointerleave', ()=>{ const c = edEl('edCursor'); if(c) c.style.display='none'; });

  edMsg('正在载入…');
  try{
    ED.baseBmp = await createImageBitmap(opts.blob);
    ED.origBmp = ED.baseBmp;
  }catch(e){ edMsg('图片载入失败'); return; }
  if(opts.photoURL){
    try{ ED.photoBmp = await createImageBitmap(await (await fetch(opts.photoURL)).blob()); }
    catch(e){ ED.photoBmp = null; }
  }
  edMsg('');
  edSetCanvas(ED.baseBmp.width, ED.baseBmp.height);
  edRender();
  edTool('erase'); edSize(34);
}

function edClose(){
  const m = edEl('edMask'); if(m) m.remove();
  const c = edEl('edCursor'); if(c) c.remove();
  ED = null;
}
function edSetCanvas(w,h){
  if(!ED) return;
  ED.cv.width = w; ED.cv.height = h;
  ED.natW = w; ED.natH = h;
  const st = edEl('edStage');
  const avail = Math.max(160, (st ? st.clientWidth : 420) - 20);
  ED.baseW = Math.min(w, avail);        /* 小图按 1:1 显示，不糊 */
  edApplyZoom();
}
function edApplyZoom(){
  if(!ED) return;
  ED.cv.style.width = Math.round((ED.baseW||ED.cv.width) * ED.zoom)+'px';
  ED.cv.style.height = 'auto';
  const t = edEl('edZoomTxt'); if(t) t.textContent = Math.round(ED.zoom*100)+'%';
}
function edRender(){
  if(!ED || !ED.baseBmp) return;
  const {cv,ctx} = ED;
  ctx.setTransform(1,0,0,1,0,0);
  ctx.globalCompositeOperation = 'source-over';
  ctx.globalAlpha = 1;
  ctx.clearRect(0,0,cv.width,cv.height);
  ctx.drawImage(ED.baseBmp,0,0);
  for(const s of ED.strokes) edPaintStroke(s);
  edSyncCount();
}
function edSyncCount(){
  const t = edEl('edStrokeTxt');
  if(t && ED) t.textContent = ED.strokes.length + ' 笔';
}
/* 沿点集画一笔（单点画圆） */
function edPath(ctx, pts, lw){
  ctx.lineWidth = Math.max(0.5, lw);
  ctx.beginPath();
  if(pts.length === 1){
    ctx.arc(pts[0].x, pts[0].y, Math.max(0.5, lw/2), 0, Math.PI*2);
    ctx.fill();
    return;
  }
  ctx.moveTo(pts[0].x, pts[0].y);
  for(let i=1;i<pts.length-1;i++){
    const a=pts[i], b=pts[i+1];
    ctx.quadraticCurveTo(a.x, a.y, (a.x+b.x)/2, (a.y+b.y)/2);
  }
  const last = pts[pts.length-1];
  ctx.lineTo(last.x, last.y);
  ctx.stroke();
}
/* 完整重绘一笔：擦除=destination-out；恢复=用原始底图裁剪回笔迹 */
function edPaintStroke(s){
  if(!s || !s.pts.length) return;
  const {cv,ctx} = ED;
  if(s.mode === 'erase'){
    ctx.save();
    ctx.globalCompositeOperation = 'destination-out';
    ctx.lineCap = 'round'; ctx.lineJoin = 'round';
    ctx.strokeStyle = '#000'; ctx.fillStyle = '#000';
    for(const [k,a] of ED_PASSES){
      ctx.globalAlpha = a;
      edPath(ctx, s.pts, Math.max(1, s.w*k));
    }
    ctx.restore();
  }else{
    const sc = edScratch(cv.width, cv.height), sx = sc.getContext('2d');
    sx.setTransform(1,0,0,1,0,0);
    sx.globalCompositeOperation = 'source-over'; sx.globalAlpha = 1;
    sx.clearRect(0,0,sc.width,sc.height);
    sx.drawImage(ED.baseBmp,0,0);
    sx.globalCompositeOperation = 'destination-in';
    sx.lineCap='round'; sx.lineJoin='round'; sx.strokeStyle='#000'; sx.fillStyle='#000';
    edPath(sx, s.pts, Math.max(1, s.w));
    sx.globalCompositeOperation = 'source-over';
    ctx.save(); ctx.globalCompositeOperation='source-over'; ctx.globalAlpha=1;
    ctx.drawImage(sc,0,0); ctx.restore();
  }
}
/* 拖动过程中的增量绘制（松手后会整体重绘，边缘更干净） */
function edDrawSeg(s, from, to){
  const {ctx} = ED;
  const lw = Math.max(1, s.w);
  if(s.mode === 'erase'){
    ctx.save(); ctx.globalCompositeOperation='destination-out';
    ctx.lineCap='round'; ctx.lineJoin='round'; ctx.strokeStyle='#000';
    for(const [k,a] of ED_PASSES){
      ctx.globalAlpha = a; ctx.lineWidth = Math.max(1, lw*k);
      ctx.beginPath(); ctx.moveTo(from.x, from.y); ctx.lineTo(to.x, to.y); ctx.stroke();
    }
    ctx.restore();
  }else{
    edPaintStroke(s);
  }
}

function edPos(e){
  const cv = ED.cv, r = cv.getBoundingClientRect();
  const k = r.width ? cv.width/r.width : 1;
  return { x:(e.clientX-r.left)*k, y:(e.clientY-r.top)*(r.height ? cv.height/r.height : 1), k };
}
function edDown(e){
  if(!ED) return;
  if(ED.mode === 'bbox'){ edBBoxStart(e); return; }
  if(ED.tool === 'move'){
    const st = edEl('edStage');
    ED.pan = { x:e.clientX, y:e.clientY, l:st.scrollLeft, t:st.scrollTop };
    return;
  }
  if(!ED.baseBmp) return;
  const p = edPos(e);
  ED.cur = { mode:ED.tool, w:Math.max(1, ED.size*p.k), pts:[{x:p.x, y:p.y}] };
  ED.drawing = true;
  try{ ED.cv.setPointerCapture(e.pointerId); }catch(_){}
  edPaintStroke(ED.cur);
  e.preventDefault();
}
function edMove(e){
  if(!ED) return;
  const c = edEl('edCursor');
  if(ED.pan){
    const st = edEl('edStage');
    st.scrollLeft = ED.pan.l - (e.clientX - ED.pan.x);
    st.scrollTop  = ED.pan.t - (e.clientY - ED.pan.y);
    e.preventDefault(); return;
  }
  if(ED.mode === 'bbox'){ if(ED.rectDrag) edBBoxMove(e); return; }
  if(c && ED.baseBmp && ED.tool !== 'move'){
    const r = ED.cv.getBoundingClientRect();
    if(e.clientX>=r.left && e.clientX<=r.right && e.clientY>=r.top && e.clientY<=r.bottom){
      c.style.display='block';
      c.style.width = ED.size+'px'; c.style.height = ED.size+'px';
      c.style.left = (e.clientX - ED.size/2)+'px'; c.style.top = (e.clientY - ED.size/2)+'px';
    }else{ c.style.display='none'; }
  }
  if(!ED.drawing || !ED.cur) return;
  const p = edPos(e), pts = ED.cur.pts, last = pts[pts.length-1];
  if(Math.hypot(p.x-last.x, p.y-last.y) < Math.max(1, ED.cur.w*0.14)) return;
  pts.push({x:p.x, y:p.y});
  edDrawSeg(ED.cur, last, {x:p.x, y:p.y});
  e.preventDefault();
}
function edUp(e){
  if(!ED) return;
  if(ED.mode === 'bbox'){ edBBoxEnd(e); return; }
  if(ED.pan){ ED.pan = null; return; }
  if(!ED.drawing) return;
  ED.drawing = false;
  if(ED.cur && ED.cur.pts.length){
    ED.strokes.push(ED.cur);
    ED.cur = null;
    edRender();
  }
  try{ ED.cv.releasePointerCapture(e.pointerId); }catch(_){}
}

function edTool(t){
  if(!ED) return;
  ED.tool = t;
  [['edTErase','erase'],['edTRestore','restore'],['edTMove','move']].forEach(([id,k])=>{
    const b = edEl(id); if(b) b.classList.toggle('on', k===t);
  });
  ED.cv.style.cursor = t==='move' ? 'grab' : 'crosshair';
  const c = edEl('edCursor'); if(c && t==='move') c.style.display='none';
}
function edSize(v){ if(!ED) return; ED.size = +v; const t = edEl('edSizeTxt'); if(t) t.textContent = v; }
function edZoom(dir){
  if(!ED) return;
  ED.zoom = Math.max(1, Math.min(4, ED.zoom + (dir>0?1:-1)));
  edApplyZoom();
}
function edUndo(){
  if(!ED) return;
  if(ED.mode === 'bbox') return toast('先框选主体完成重抠，再撤销笔划');
  if(!ED.strokes.length) return toast('没有可撤销的笔划');
  ED.strokes.pop(); edRender();
}
function edReset(){
  if(!ED) return;
  if(ED.mode === 'bbox') return toast('先框选主体完成重抠');
  ED.strokes = []; ED.baseBmp = ED.origBmp; edRender();
  toast('已回到自动抠图结果');
}
/* 一键收紧 1px 边缘：去掉背景残留的描边 */
async function edTighten(){
  if(!ED || !ED.baseBmp) return;
  const w = ED.baseBmp.width, h = ED.baseBmp.height;
  const t = document.createElement('canvas'); t.width=w; t.height=h;
  const tc = t.getContext('2d', {willReadFrequently:true});
  tc.drawImage(ED.baseBmp,0,0);
  const im = tc.getImageData(0,0,w,h), a = im.data;
  const src = new Uint8Array(w*h);
  for(let i=0;i<w*h;i++) src[i] = a[i*4+3];
  const er = new Uint8Array(w*h);
  for(let y=0;y<h;y++) for(let x=0;x<w;x++){
    let m = 255;
    for(let dy=-1;dy<=1;dy++){
      const yy=y+dy; if(yy<0||yy>=h) continue;
      for(let dx=-1;dx<=1;dx++){
        const xx=x+dx; if(xx<0||xx>=w) continue;
        const v = src[yy*w+xx]; if(v<m) m=v;
      }
    }
    er[y*w+x] = m;
  }
  const sm = blurAlpha(er, w, h, 1);
  for(let i=0;i<w*h;i++) a[i*4+3] = sm[i];
  tc.putImageData(im,0,0);
  try{ ED.baseBmp = await createImageBitmap(t); }catch(e){ return toast('处理失败'); }
  ED.strokes = []; edRender();
  toast('边缘已收紧 1px ✅');
}

/* ---- 形态学：收缩 / 膨胀 1~5px；膨胀时把新增像素的颜色向前景扩散，避免带进背景色 ---- */
function edMorphR(v){ if(!ED) return; ED.morphR = +v; const t = edEl('edMorphTxt'); if(t) t.textContent = v; }
async function edMorph(kind){
  if(!ED || !ED.baseBmp) return;
  const r = Math.max(1, Math.min(5, ED.morphR || 2));
  const w = ED.baseBmp.width, h = ED.baseBmp.height;
  const t = document.createElement('canvas'); t.width=w; t.height=h;
  const tc = t.getContext('2d', {willReadFrequently:true});
  tc.drawImage(ED.baseBmp, 0, 0);
  const im = tc.getImageData(0, 0, w, h), a = im.data;
  const orig = new Uint8Array(w*h);
  for(let i=0;i<w*h;i++) orig[i] = a[i*4+3];
  let src = Uint8Array.from(orig);
  for(let step=0; step<r; step++){
    const nxt = new Uint8Array(w*h);
    for(let y=0;y<h;y++){
      for(let x=0;x<w;x++){
        let v = kind==='shrink' ? 255 : 0;
        for(let dy=-1;dy<=1;dy++){
          const yy=y+dy; if(yy<0||yy>=h) continue;
          for(let dx=-1;dx<=1;dx++){
            const xx=x+dx; if(xx<0||xx>=w) continue;
            const q = src[yy*w+xx];
            if(kind==='shrink'){ if(q < v) v = q; }
            else { if(q > v) v = q; }
          }
        }
        nxt[y*w+x] = v;
      }
    }
    src = nxt;
  }
  if(kind === 'grow'){
    /* 被膨胀出来的像素原本几乎透明，RGB 多半是背景色 → 用 3x3 内最不透明的邻近颜色覆盖 */
    const rgb = new Uint8Array(w*h*3);
    for(let i=0;i<w*h;i++){ rgb[i*3]=a[i*4]; rgb[i*3+1]=a[i*4+1]; rgb[i*3+2]=a[i*4+2]; }
    for(let y=1;y<h-1;y++){
      for(let x=1;x<w-1;x++){
        const i = y*w+x;
        if(src[i] <= orig[i] + 16 || orig[i] > 60) continue;
        let bi = -1, ba = -1;
        for(let dy=-1;dy<=1;dy++){
          for(let dx=-1;dx<=1;dx++){
            if(!dx && !dy) continue;
            const j = (y+dy)*w + (x+dx);
            if(orig[j] > ba){ ba = orig[j]; bi = j; }
          }
        }
        if(bi >= 0 && ba > 40){
          a[i*4] = rgb[bi*3]; a[i*4+1] = rgb[bi*3+1]; a[i*4+2] = rgb[bi*3+2];
        }
      }
    }
  }
  const sm = blurAlpha(src, w, h, 1);
  for(let i=0;i<w*h;i++) a[i*4+3] = sm[i];
  tc.putImageData(im, 0, 0);
  try{ ED.baseBmp = await createImageBitmap(t); }catch(e){ return toast('处理失败'); }
  ED.strokes = []; edRender();
  toast(kind==='shrink' ? ('边缘已收缩 '+r+'px ✅') : ('边缘已膨胀 '+r+'px ✅'));
}

/* 平滑边缘：alpha 做两次可分离模糊，锯齿变柔顺 */
async function edSmooth(){
  if(!ED || !ED.baseBmp) return;
  const w = ED.baseBmp.width, h = ED.baseBmp.height;
  const t = document.createElement('canvas'); t.width=w; t.height=h;
  const tc = t.getContext('2d', {willReadFrequently:true});
  tc.drawImage(ED.baseBmp, 0, 0);
  const im = tc.getImageData(0, 0, w, h), a = im.data;
  const src = new Uint8Array(w*h);
  for(let i=0;i<w*h;i++) src[i] = a[i*4+3];
  const sm = blurAlpha(src, w, h, 2);
  for(let i=0;i<w*h;i++) a[i*4+3] = sm[i];
  tc.putImageData(im, 0, 0);
  try{ ED.baseBmp = await createImageBitmap(t); }catch(e){ return toast('处理失败'); }
  ED.strokes = []; edRender();
  toast('边缘已平滑 ✅');
}

/* 用原图重新抠一版（可带框） */
async function edRecut(strength, bbox){
  if(!ED) return;
  if(!ED.photoBmp) return toast('缺少原图，只能手动修边');
  edMsg('正在重新抠图…');
  try{
    const c = await cutoutFromImage(ED.photoBmp, strength, bbox || ED.bbox);
    ED.baseBmp = await createImageBitmap(c.blob);
    ED.origBmp = ED.baseBmp;
    ED.strokes = []; ED.zoom = 1; ED.mode = 'brush';
    edSetCanvas(ED.baseBmp.width, ED.baseBmp.height);
    const z = edEl('edZoomTxt'); if(z) z.textContent='100%';
    edRender();
    toast(c.muted ? '背景较复杂，可用笔刷修一下' : '重新抠图完成 ✅');
  }catch(e){ toast('抠图失败：'+(e.message||e)); }
  finally{ edMsg(''); }
}

/* 框选主体：框外一律当背景，比 AI 猜的框更准 */
function edBBox(){
  if(!ED || !ED.photoBmp) return toast('缺少原图，无法框选');
  ED.mode = 'bbox'; ED.strokes = []; ED.zoom = 1; ED.rectDrag = null;
  edSetCanvas(ED.photoBmp.width, ED.photoBmp.height);
  const z = edEl('edZoomTxt'); if(z) z.textContent='100%';
  const c = edEl('edCursor'); if(c) c.style.display='none';
  edBBoxPaint();
  toast('在原图上拖出一个框，圈住主体');
}
function edBBoxPaint(){
  if(!ED || !ED.photoBmp) return;
  const {ctx,cv} = ED, d = ED.rectDrag;
  ctx.setTransform(1,0,0,1,0,0);
  ctx.globalCompositeOperation='source-over'; ctx.globalAlpha=1;
  ctx.clearRect(0,0,cv.width,cv.height);
  ctx.drawImage(ED.photoBmp,0,0);
  if(!d) return;
  const x=Math.min(d.x0,d.x1), y=Math.min(d.y0,d.y1);
  const w=Math.abs(d.x1-d.x0), h=Math.abs(d.y1-d.y0);
  ctx.save();
  ctx.fillStyle='rgba(0,0,0,.38)';
  ctx.beginPath(); ctx.rect(0,0,cv.width,cv.height); ctx.rect(x,y,w,h);
  ctx.fill('evenodd');
  ctx.strokeStyle='#3a9e6e'; ctx.lineWidth=Math.max(2, cv.width/320);
  ctx.strokeRect(x,y,w,h);
  ctx.restore();
}
function edBBoxStart(e){
  const p = edPos(e);
  ED.rectDrag = {x0:p.x, y0:p.y, x1:p.x, y1:p.y};
  try{ ED.cv.setPointerCapture(e.pointerId); }catch(_){}
  edBBoxPaint();
  e.preventDefault();
}
function edBBoxMove(e){
  const p = edPos(e);
  ED.rectDrag.x1 = p.x; ED.rectDrag.y1 = p.y;
  edBBoxPaint();
  e.preventDefault();
}
function edBBoxEnd(e){
  if(!ED || !ED.rectDrag) return;
  const cv = ED.cv, d = ED.rectDrag; ED.rectDrag = null;
  const w = Math.abs(d.x1-d.x0), h = Math.abs(d.y1-d.y0);
  if(w < cv.width*0.05 || h < cv.height*0.05){
    toast('框太小了，重新画一个'); edBBoxPaint(); return;
  }
  const bbox = [Math.min(d.x0,d.x1)/cv.width, Math.min(d.y0,d.y1)/cv.height, w/cv.width, h/cv.height];
  ED.bbox = bbox;
  edRecut('auto', bbox);
}

async function edSave(){
  if(!ED) return;
  if(ED.mode === 'bbox') return toast('请先框选主体，等重抠完成后再保存');
  const btn = edEl('edSaveBtn'); busy(btn, true, '保存中…');
  try{
    const blob = await new Promise(r=>ED.cv.toBlob(r,'image/png'));
    if(!blob) throw new Error('导出失败');
    await ED.onSave(blob);
    edClose();
  }catch(e){ toast('保存失败：'+(e.message||e)); busy(btn, false); }
}
async function edDownload(){
  if(!ED) return;
  const blob = await new Promise(r=>ED.cv.toBlob(r,'image/png'));
  if(!blob) return toast('导出失败');
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = '抠图.png';
  document.body.appendChild(a); a.click(); a.remove();
  setTimeout(()=>URL.revokeObjectURL(a.href), 4000);
  toast('已保存透明 PNG 🖼️');
}

/* ================= 地图 ================= */
let mapObj=null, markerLayer=null;
function pawStyles(){
  return { paw:new TMap.MarkerStyle({ width:30, height:38, anchor:{x:15,y:38}, src:PAW_SVG }) };
}
function initMapTab(){
  const box=document.getElementById('mapTab');
  if(typeof TMap==='undefined'){
    box.innerHTML='<div class="loading">地图加载中…</div>';
    let n=0;
    const t=setInterval(()=>{
      if(typeof TMap!=='undefined'){ clearInterval(t); initMapTab(); }
      else if(++n>12){ clearInterval(t); box.innerHTML='<div class="empty"><span class="big">🗺️</span>地图组件加载失败，请检查网络后刷新<br><span class="sub" style="margin-top:8px;display:block">遭遇地点仍保存在图鉴里，可点开卡片查看坐标</span></div>'; renderMapList(); }
    }, 400);
    return;
  }
  if(!mapObj){
    mapObj = new TMap.Map('mapTab', { zoom:12, center:new TMap.LatLng(31.2304,121.4737) });
    markerLayer = new TMap.MultiMarker({ map:mapObj, styles:pawStyles() });
    markerLayer.on('click', async (evt)=>{
      const id=evt.geometry?.id; const d=S.dex.find(x=>String(x.id)===String(id));
      if(d) showCard(d.id);
    });
  }
  refreshMapMarkers();
}
function refreshMapMarkers(){
  if(!markerLayer||!mapObj) { renderMapList(); return; }
  const pts = S.dex.filter(d=>d.lat&&d.lng).map(d=>({
    id:String(d.id), styleId:'paw', position:new TMap.LatLng(+d.lat,+d.lng), properties:{name:d.name}
  }));
  markerLayer.setGeometries(pts);
  document.getElementById('mapCount').textContent = `${pts.length} 个遭遇地点 · ${S.dex.length-pts.length} 个未标记`;
  renderMapList();
  if(pts.length){
    const last=pts[0];
    if(!mapObj._fitDone){ mapObj.setCenter(last.position); mapObj.setZoom(14); mapObj._fitDone=true; }
  }
}
/* 地图下方列表：即使地图瓦片加载失败，位置信息也始终可见 */
function renderMapList(){
  const el=document.getElementById('mapList'); if(!el) return;
  const marked=S.dex.filter(d=>d.lat&&d.lng), unmarked=S.dex.filter(d=>!(d.lat&&d.lng));
  el.innerHTML =
    (marked.length?`<div class="card" style="padding:10px 14px;margin-bottom:10px"><b style="font-size:13px">🐾 最近遭遇</b>
      ${marked.map(d=>`<div class="h-row" style="padding:7px 0;border-bottom:1px solid var(--line);cursor:pointer" onclick="showCard(${d.id})">
        <span style="font-size:15px">${esc(d.name)}</span>
        <span class="sub">${(+d.lat).toFixed(2)}, ${(+d.lng).toFixed(2)}</span>
        <span class="sub" style="margin-left:auto">${fmtTime(d.created_at)}</span></div>`).join('')}</div>`:'')
  + (unmarked.length?`<div class="card" style="padding:10px 14px"><b style="font-size:13px">📍 未标记的伙伴</b>
      ${unmarked.map(d=>`<div class="h-row" style="padding:7px 0;border-bottom:1px solid var(--line)">
        <span style="font-size:15px">${esc(d.name)}</span>
        <button class="btn sm" style="margin-left:auto" onclick="openGeoPicker(${d.id})">补标记</button></div>`).join('')}</div>`:'')
  + (!S.dex.length?'<div class="empty"><span class="big">🐾</span>还没有精灵，先去图鉴扫描一只吧</div>':'');
}

/* ---------- 手动选点 / 补标记位置 ---------- */
let geoPick=null;   // { map, layer, picked }
function openGeoPicker(id){
  const d = S.dex.find(x=>x.id===id); if(!d) return;
  geoPick = { picked: d.lat? {lat:+d.lat, lng:+d.lng} : null, map:null, layer:null };
  openModal(`
    <h3>📍 ${d.lat?'调整':'标记'}「${esc(d.name)}」的遭遇地点</h3>
    <div class="sub">在地图上点击选点${d.lat?'，爪印会移动到新位置':'，或直接使用手机当前定位'}</div>
    <div id="geoMap" style="height:290px;border-radius:14px;overflow:hidden;margin:10px 0;border:1.5px solid var(--line)"></div>
    <div class="sub" id="geoTxt">${geoPick.picked?`当前：${geoPick.picked.lat.toFixed(5)}, ${geoPick.picked.lng.toFixed(5)}`:'未选择位置'}</div>
    <div class="grid2" style="margin-top:10px">
      <button class="btn sec sm" onclick="geoUseCurrent()">📱 用当前位置</button>
      <button class="btn sm" onclick="geoSave(${id})">💾 保存位置</button>
    </div>`);
  setTimeout(()=>{
    const box=document.getElementById('geoMap'); if(!box) return;
    if(typeof TMap==='undefined'){ box.innerHTML='<div class="empty" style="padding:60px 10px">地图组件加载失败<br>请改用「用当前位置」</div>'; return; }
    const center = geoPick.picked? new TMap.LatLng(geoPick.picked.lat,geoPick.picked.lng)
      : (mapObj? mapObj.getCenter() : new TMap.LatLng(31.2304,121.4737));
    geoPick.map = new TMap.Map('geoMap',{ zoom:14, center });
    geoPick.layer = new TMap.MultiMarker({ map:geoPick.map, styles:pawStyles() });
    if(geoPick.picked) geoPick.layer.setGeometries([{id:'pick',styleId:'paw',position:new TMap.LatLng(geoPick.picked.lat,geoPick.picked.lng)}]);
    geoPick.map.on('click', e=>{
      if(!e.latLng) return;
      geoPick.picked = { lat:e.latLng.lat, lng:e.latLng.lng };
      geoPick.layer.setGeometries([{id:'pick',styleId:'paw',position:new TMap.LatLng(geoPick.picked.lat,geoPick.picked.lng)}]);
      const t=document.getElementById('geoTxt');
      if(t) t.textContent=`已选：${geoPick.picked.lat.toFixed(5)}, ${geoPick.picked.lng.toFixed(5)}`;
    });
  }, 120);
}
function geoMovePin(){
  if(!geoPick||!geoPick.picked||!geoPick.layer) return;
  geoPick.layer.setGeometries([{id:'pick',styleId:'paw',position:new TMap.LatLng(geoPick.picked.lat,geoPick.picked.lng)}]);
  if(geoPick.map){ geoPick.map.setCenter(new TMap.LatLng(geoPick.picked.lat,geoPick.picked.lng)); }
  const t=document.getElementById('geoTxt');
  if(t) t.textContent=`已选：${geoPick.picked.lat.toFixed(5)}, ${geoPick.picked.lng.toFixed(5)}`;
}
function geoUseCurrent(){
  if(!geoPick) return;
  const t=document.getElementById('geoTxt');
  if(t) t.textContent='定位中…';
  navigator.geolocation.getCurrentPosition(p=>{
    geoPick.picked={lat:p.coords.latitude, lng:p.coords.longitude};
    geoMovePin();
  }, err=>{
    if(t) t.textContent='定位失败（'+(err.message||err.code)+'）· 请在地图上点击选点';
  }, {timeout:8000, enableHighAccuracy:true});
}
async function geoSave(id){
  if(!geoPick||!geoPick.picked) return toast('请先在地图上点击选点，或用当前定位');
  const {lat,lng} = geoPick.picked;
  try{
    await dbf('pokedex').update({ lat, lng }).eq('id', id).select();
    const d=S.dex.find(x=>x.id===id);
    if(d){ d.lat=lat; d.lng=lng; }
    toast('已标记遭遇地点 🐾');
    closeModal();
    if(markerLayer) refreshMapMarkers();
    renderMapList();
  }catch(e){ toast('保存失败：'+(e.message||e)); }
}

/* ================= 社区（救助信息/救助） ================= */
function openModal(html){
  const root=document.getElementById('modalRoot');
  root.innerHTML =
    `<div class="modal-mask" onclick="if(event.target===this)closeModal()"><div class="modal">
      <button class="x" onclick="closeModal()">✕</button><div class="grip"></div>${html}</div></div>`;
  /* 头像等媒体可能是 local:// / data: 键，需要异步解析成真实 URL */
  attachMedia(root);
}
function closeModal(){ document.getElementById('modalRoot').innerHTML=''; if(window._detailMap){ window._detailMap.destroy(); window._detailMap=null; } }

/* 兼容刷新入口：社区列表复用 loadReports */
function renderCommunity(){ if(document.getElementById('reportList')) loadReports(); }

async function loadReports(){
  const seg=document.getElementById('cSeg');
  const filters=[['all','全部'],['open','待救助'],['fundraising','定向认捐中'],['treating','救治中'],['adoptable','待领养'],['adopted','已领养'],['released','已放生']];
  seg.innerHTML=filters.map(([k,l])=>`<button class="${S.cFilter===k?'on':''}" onclick="S.cFilter='${k}';loadReports()">${l}</button>`).join('');
  const list=document.getElementById('reportList');
  list.innerHTML='<div class="loading">加载救助动态…</div>';
  const { data, error } = await dbf('stray_reports').select('*').order('created_at',{ascending:false}).limit(50);
  if(error){ list.innerHTML=`<div class="empty">加载失败：${esc(error.message)}</div>`; return; }
  S.reports=data||[];
  const shown = S.cFilter==='all'? S.reports : S.reports.filter(r=>r.status===S.cFilter);
  if(!shown.length){ list.innerHTML='<div class="empty"><span class="big">🌿</span>暂无相关动态</div>'; return; }
  list.innerHTML = shown.map(r=>`
    <div class="card" onclick="openReportDetail(${r.id})" style="cursor:pointer">
      <div class="h-row">
        ${r.photo_path?`<img data-media="${esc(r.photo_path)}" style="width:64px;height:64px;border-radius:12px;object-fit:cover">`:'<div class="avatar">🐾</div>'}
        <div class="lbody">
          <div class="ltop">${stBadge(r.status)} <b style="font-size:14px">${esc(r.reporter_name||'爱心市民')}</b><span class="sub">${fmtTime(r.created_at)}</span></div>
          <div style="font-size:13px;margin-top:4px;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden">${esc(r.description)}</div>
          <div class="sub" style="margin-top:4px">${r.captured_by_name?'🏥 '+esc(r.captured_by_name):''} ${r.lat?'📍 已标记位置':''}</div>
        </div>
      </div>
    </div>`).join('');
  attachMedia(list);
}
let newReportCtx={photo:null, lat:null, lng:null};
function openNewReport(){
  if(needLogin()) return;
  newReportCtx={photo:null,lat:null,lng:null};
  openModal(`
    <h3>🆘 登记救助信息</h3>
    <div class="sub">描述小动物的情况，附上照片和位置，等待官方认证医院前往救助</div>
    <label class="fl">现场照片</label>
    <input type="file" accept="image/*" capture="environment" onchange="nrPhoto(this)">
    <div id="nrPrev" style="margin-top:10px"></div>
    <label class="fl">情况描述</label>
    <textarea id="nrDesc" placeholder="例如：小区东门绿化带有一只受伤的流浪猫，后腿疑似骨折，精神萎靡…"></textarea>
    <label class="fl">位置</label>
    <button class="btn sec sm" onclick="nrLocate()">📍 自动获取当前位置</button>
    <span class="sub" id="nrLocTxt" style="margin-left:8px">未获取</span>
    <button class="btn" style="margin-top:16px" id="nrSubmit" onclick="submitReport()">登记救助信息</button>`);
}
async function nrPhoto(input){
  const f=input.files?.[0]; if(!f) return;
  newReportCtx.photo=await compressImage(f);
  document.getElementById('nrPrev').innerHTML=`<img class="scan-preview" src="${await fileToDataURL(newReportCtx.photo)}">`;
}
async function nrLocate(){
  const el=document.getElementById('nrLocTxt'); el.textContent='定位中…';
  navigator.geolocation.getCurrentPosition(p=>{
    newReportCtx.lat=p.coords.latitude; newReportCtx.lng=p.coords.longitude;
    el.textContent=`已获取 (${p.coords.latitude.toFixed(4)}, ${p.coords.longitude.toFixed(4)})`;
  }, ()=>{ el.textContent='定位失败，请检查权限'; }, {timeout:8000});
}
async function submitReport(){
  const desc=document.getElementById('nrDesc').value.trim();
  if(!desc) return toast('请描述情况');
  if(!newReportCtx.photo) return toast('请上传现场照片');
  if(!newReportCtx.lat) return toast('请先获取位置（方便医院找到小动物）');
  busy(document.getElementById('nrSubmit'),true,'发布中…');
  try{
    const photo=await uploadFile(newReportCtx.photo,'stray');
    const name=myName();
    const { error } = await dbf('stray_reports').insert({
      reporter_name:name, description:desc, photo_path:photo,
      lat:newReportCtx.lat, lng:newReportCtx.lng, status:'open' });
    if(error) throw error;
    toast('已发布，等待医院响应 🙏'); closeModal(); loadReports();
  }catch(e){ toast('发布失败：'+(e.message||e)); busy(document.getElementById('nrSubmit'),false); }
}

async function openReportDetail(id){
  const r=S.reports.find(x=>x.id===id); if(!r) return;
  window._currentReportId=id;
  const mine = S.user && r.owner_id===S.user.id;
  const iAmCapturer = S.user && r.captured_by===S.user.id;
  let fr=null, treatments=[], donors=[];
  if(r.status!=='open'){
    const frR = await dbf('fundraisers').select('*').eq('rescue_id', r.id).order('created_at',{ascending:false}).limit(1);
    fr = frR.data?.[0]||null;
  }
  if(fr){ const dR=await dbf('donations').select('*').eq('fundraiser_id',fr.id).order('created_at',{ascending:false}).limit(20); donors=dR.data||[]; }
  if(['captured','fundraising','treating','adoptable','adopted','released'].includes(r.status)){
    const tR=await dbf('treatments').select('*').eq('rescue_id', r.id).order('created_at',{ascending:true}); treatments=tR.data||[];
  }
  const pct = fr? Math.min(100, (Number(fr.raised)/Number(fr.target))*100):0;
  let adoptBox='';
  if(r.status==='adoptable' && r.adopt_deadline){
    const days=Math.ceil((new Date(r.adopt_deadline)-Date.now())/86400000);
    adoptBox = r.outcome_kind==='adoption' ? `<div class="count-box">🏡 <b>开放领养中</b> · 领养等待期 <b>${days>0?days:0}</b> 天 / 共 7 天<br>
      <span class="sub">${days>0?'领养申请将在等待期结束后确认':'等待期已结束'}</span></div>`
      : `<div class="notice">🌿 这只小动物已被治愈并<strong>放归自然</strong></div>`;
  }
  openModal(`
    <h3>${stBadge(r.status)} 救助档案 #${r.id}</h3>
    <div class="sub">发布：${esc(r.reporter_name)} · ${fmtTime(r.created_at)}${r.captured_at?` · 捕捉：${esc(r.captured_by_name||'')} ${fmtTime(r.captured_at)}`:''}</div>
    ${r.photo_path?`<img data-media="${esc(r.photo_path)}" style="width:100%;border-radius:14px;margin:12px 0;max-height:260px;object-fit:cover">`:''}
    <p style="font-size:14px;line-height:1.7">${esc(r.description)}</p>
    ${r.capture_photo?`<div><div class="fl" style="font-size:12px;color:var(--sub);margin:12px 0 5px;font-weight:600">✅ 捕捉证明照片</div><img data-media="${esc(r.capture_photo)}" style="width:100%;border-radius:14px;max-height:220px;object-fit:cover"></div>`:''}
    <div id="dtMap" class="map-mini"></div>
    ${adoptBox}
    ${fr?`<div class="card" style="box-shadow:none;border:1.5px solid var(--line);margin:12px 0">
      <div class="h-row"><b>💰 ${esc(fr.title||'救助项目')}</b><span class="sub" style="margin-left:auto">${fr.status==='pending_review'?'待后台审核':fr.status==='active'?'集资中':fr.status==='closed'?'已达标关闭':'未通过'}</span></div>
      ${fr.status!=='pending_review'&&fr.status!=='rejected'?`
      <div class="progress"><i style="width:${pct}%"></i></div>
      <div class="h-row"><b style="color:var(--orange)">${money(fr.raised)}</b><span class="sub">/ 目标 ${money(fr.target)}</span>
      <span class="sub" style="margin-left:auto">${pct.toFixed(0)}%</span></div>
      ${fr.status==='active'?`<div class="grid2" style="margin-top:10px"><input id="donAmt" type="number" min="1" step="1" placeholder="爱心金额¥"><button class="btn warn sm" onclick="donate(${fr.id})">献爱心</button></div>`:''}
      ${donors.length?`<div class="sub" style="margin-top:8px">❤️ ${donors.map(d=>esc(d.donor_name)+' '+money(d.amount)).join(' · ')}</div>`:''}`:''}
    </div>`:''}
    ${treatments.length?`<div style="margin:14px 0"><b style="font-size:14px">🩺 救治过程</b><div class="timeline">${treatments.map(t=>`
      <div class="ti"><div class="tt">${esc(t.hospital_name||'医院')}</div><div class="sub">${fmtTime(t.created_at)}</div>
      <div class="td">${esc(t.content)}</div>${(t.media||[]).map(m=>`<div data-mbox="${esc(m)}"></div>`).join('')}</div>`).join('')}</div></div>`:''}
    ${mine&&r.status==='open'?`<div class="sub" style="margin:10px 0">你的救助信息已登记，等待医院认领救助</div>`:''}
    ${iAmCapturer&&r.status==='captured'&&!fr?`<button class="btn warn" style="margin-top:12px" onclick="openCreateFundraiser(${r.id})">💰 设置救助预算，申请开放定向认捐</button>`:''}
  `);
  attachMedia(document.getElementById('modalRoot'));
  document.querySelectorAll('[data-mbox]').forEach(async box=>{
    const path=box.dataset.mbox;
    try{
      const url=await mediaURL(path);
      const isVid=/\.(mp4|mov|webm|m4v)$/i.test(path)||path.includes('video');
      box.outerHTML = isVid? `<video src="${url}" controls style="width:100%;border-radius:10px;margin-top:6px"></video>`
        : `<img src="${url}" style="width:100%;border-radius:10px;margin-top:6px">`;
    }catch(e){ box.outerHTML='<span class="sub">[媒体加载失败]</span>'; }
  });
  if(typeof TMap!=='undefined' && r.lat){
    try{
      const m=new TMap.Map('dtMap',{zoom:15, center:new TMap.LatLng(+r.lat,+r.lng)});
      window._detailMap=m;
      new TMap.MultiMarker({ map:m, styles:{ p:new TMap.MarkerStyle({width:26,height:34,anchor:{x:13,y:34},
        src:'data:image/svg+xml,'+encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" width="26" height="34"><path d="M13 0C5.8 0 0 5.5 0 12.4c0 5.7 4 8.3 7.6 9.9 2.1.9 2.9 2.2 3.4 4.4L13 34l2-7.3c.5-2.2 1.3-3.5 3.4-4.4C22 20.7 26 18.1 26 12.4 26 5.5 20.2 0 13 0z" fill="%23e5484d"/><circle cx="13" cy="12" r="4.8" fill="%23fff"/></svg>')})},
        geometries:[{id:'1',styleId:'p',position:new TMap.LatLng(+r.lat,+r.lng)}]});
    }catch(e){}
  }
}
async function donate(fid){
  if(needLogin()) return;
  const amt=+document.getElementById('donAmt').value;
  if(!amt||amt<=0) return toast('请输入有效的爱心金额');
  const name=myName();
  const { error } = await dbf('donations').insert({ fundraiser_id:fid, donor_name:name, amount:amt });
  if(error) return toast('认捐登记失败：'+error.message);
  toast('感谢你的爱心！❤️'); loadReports();
  if(window._currentReportId) setTimeout(()=>openReportDetail(window._currentReportId), 400);
}

/* ================= 医院端 ================= */
async function renderHospitalTab(){
  const body=document.getElementById('hospitalBody');
  if(!S.user){ body.innerHTML=`<div class="empty"><span class="big">🏥</span>正在加载医院名录…<br><button class="btn sm" style="margin-top:12px" onclick="openTrialInfo()">查看试用说明</button></div>`; return; }
  if(!S.hospital){
    const { data } = await dbf('hospitals').select('*').eq('status','approved').order('created_at',{ascending:false});
    body.innerHTML=`
      <div class="notice">你是普通训练家。如你是宠物医院，可注册官方账号参与救助。</div>
      <button class="btn" style="margin-bottom:14px" onclick="openHospitalRegister()">🏥 注册宠物医院官方账号</button>
      <div class="h-title" style="margin-bottom:10px">认证医院名录</div>
      <div id="hospDir"></div>`;
    renderHospDir(data||[]);
    return;
  }
  if(S.hospital.status==='pending'){
    body.innerHTML=`<div class="card"><div class="h-title">⏳ 资质审核中</div>
      <p class="sub" style="margin-top:8px">医院「${esc(S.hospital.name)}」的营业执照已提交，等待平台后台审核。审核通过后即可参与救助。</p>
      <button class="btn sec sm" style="margin-top:12px" onclick="refreshHospital()">刷新状态</button></div>`;
    return;
  }
  if(S.hospital.status==='rejected'){
    body.innerHTML=`<div class="card"><div class="h-title">❌ 认证未通过</div>
      ${S.hospital.review_note?`<div class="notice" style="margin-top:10px;white-space:pre-wrap;line-height:1.7">${esc(S.hospital.review_note)}</div>`
        :'<p class="sub" style="margin-top:8px">未通过原因未填写，请联系平台确认。</p>'}
      <p class="sub" style="margin-top:8px">按上述条款补正材料后可重新提交认证。</p>
      <button class="btn sm" style="margin-top:10px" onclick="refreshHospital()">刷新</button></div>`;
    return;
  }
  const [openR, mineR] = await Promise.all([
    dbf('stray_reports').select('*').eq('status','open').order('created_at',{ascending:false}).limit(20),
    dbf('stray_reports').select('*').eq('captured_by', S.user.id).order('created_at',{ascending:false}).limit(50)
  ]);
  const open=openR.data||[], mine=mineR.data||[];
  const rescued=mine.filter(r=>['captured','fundraising','treating','adoptable','adopted','released'].includes(r.status)).length;
  const myFrs = (await dbf('fundraisers').select('*').eq('owner_id',S.user.id).order('created_at',{ascending:false}).limit(50)).data||[];
  const pendingFr = myFrs.filter(f=>f.status==='pending_review').length;
  const revR = await dbf('reviews').select('*').eq('hospital_id',S.hospital.id).order('created_at',{ascending:false}).limit(30);
  const revs=revR.data||[];
  const avg = revs.length? revs.reduce((s,r)=>s+Number(r.rating),0)/revs.length : null;
  body.innerHTML=`
    <div class="card">
      <div class="h-row"><div class="avatar">🏥</div><div><div class="h-title">${esc(S.hospital.name)}</div>
      <span class="badge b-adopted">✅ 官方认证</span></div></div>
      <div class="grid3" style="margin-top:12px;text-align:center">
        <div><div style="font-size:22px;font-weight:800">${rescued}</div><div class="sub">累计救助</div></div>
        <div><div style="font-size:22px;font-weight:800">${avg?avg.toFixed(1):'-'}</div><div class="stars">${avg?starsOf(avg):'暂无'}</div></div>
        <div><div style="font-size:22px;font-weight:800">${S.hospital.amap_rating||'-'}</div><div class="sub">高德评分</div></div>
      </div>
      <button class="btn sec sm" style="margin-top:12px" onclick="syncAmap()">🔄 从高德地图同步评分与评价</button>
      ${revs.length?`<div style="margin-top:10px">${revs.slice(0,5).map(r=>`<div class="li"><div class="lbody"><div class="ltop"><b style="font-size:13px">${esc(r.reviewer_name)}</b><span class="stars">${starsOf(r.rating)}</span><span class="sub">${fmtTime(r.created_at)}</span></div><div style="font-size:12px">${esc(r.content||'')}</div></div></div>`).join('')}</div>`:''}
    </div>
    ${pendingFr?`<div class="count-box">⏳ 你有 ${pendingFr} 个定向认捐申请等待后台审核</div>`:''}
    <div class="h-title" style="margin:6px 0 10px">🎯 待救助信息（去认领）</div>
    ${open.length? open.map(r=>`<div class="card"><div class="h-row">
      ${r.photo_path?`<img data-media="${esc(r.photo_path)}" style="width:56px;height:56px;border-radius:10px;object-fit:cover">`:''}
      <div class="lbody"><div style="font-size:13px">${esc(r.description).slice(0,60)}</div>
      <div class="sub" style="margin-top:2px">${esc(r.reporter_name)} · ${fmtTime(r.created_at)} · 📍${(+r.lat).toFixed(2)},${(+r.lng).toFixed(2)}</div></div>
      <button class="btn sm" onclick="doCapture(${r.id})">捕捉</button></div></div>`).join('')
      : '<div class="empty">暂无待救助信息</div>'}
    <div class="h-title" style="margin:16px 0 10px">🩺 我的救助管理</div>
    ${mine.length? mine.map(r=>{
      const fr=myFrs.find(f=>f.rescue_id===r.id);
      let act='';
      if(r.status==='captured'&&(!fr||fr.status==='rejected')) act=`<button class="btn warn sm" onclick="openCreateFundraiser(${r.id})">${fr?'重新提交救助金额':'设置救助金额'}</button>`;
      if(fr&&fr.status==='active'&&r.status==='captured') act=`<span class="sub">定向认捐中，达标后开始救治</span> <button class="btn sm" onclick="startTreating(${r.id})">开始救治</button>`;
      if(r.status==='treating') act=`<button class="btn sm" onclick="openTreatment(${r.id})">上传救治进展</button> <button class="btn warn sm" onclick="finishTreatment(${r.id})">救治完成</button>`;
      if(r.status==='adoptable'&&r.outcome_kind==='adoption'&&r.adopt_status==='open') act=`<span class="sub">等待期 ${Math.max(0,Math.ceil((new Date(r.adopt_deadline)-Date.now())/86400000))}/7 天</span> <button class="btn sm" onclick="markAdopted(${r.id})">确认领养</button>`;
      return `<div class="card"><div class="h-row">
        ${r.photo_path?`<img data-media="${esc(r.photo_path)}" style="width:52px;height:52px;border-radius:10px;object-fit:cover">`:''}
        <div class="lbody"><div class="ltop">${stBadge(r.status)} <span class="sub">#${r.id} · ${fmtTime(r.created_at)}</span></div>
        <div style="font-size:13px;margin-top:3px">${esc(r.description).slice(0,50)}</div>
        ${fr?`<div class="sub" style="margin-top:3px">💰 认捐 ${money(fr.raised)}/${money(fr.target)}（${fr.status==='active'?'进行中':fr.status==='closed'?'已达标':fr.status==='rejected'?'已驳回':'审核中'}）</div>`:''}
        ${fr&&fr.status==='rejected'&&fr.review_note?`<div class="notice" style="margin-top:6px;white-space:pre-wrap;line-height:1.65;font-size:12px">${esc(fr.review_note)}</div>`:''}
        ${r.outcome_kind==='adoption'&&r.adopt_deadline?`<div class="sub">🏡 领养等待期剩余 ${Math.max(0,Math.ceil((new Date(r.adopt_deadline)-Date.now())/86400000))} 天（7天期限）</div>`:''}
        </div></div>${act?`<div style="margin-top:8px;display:flex;gap:8px;align-items:center;flex-wrap:wrap">${act}</div>`:''}</div>`;
    }).join('') : '<div class="empty">在上方认领救助信息后，这里会出现管理面板</div>'}`;
  attachMedia(body);
}
async function refreshHospital(){
  const { data } = await dbf('hospitals').select('*').eq('owner_id', S.user.id).maybeSingle();
  S.hospital=data||null; renderHospitalTab();
}
function renderHospDir(list){
  const el=document.getElementById('hospDir');
  if(!list.length){ el.innerHTML='<div class="empty">还没有认证医院</div>'; return; }
  el.innerHTML=list.map(h=>`<div class="card"><div class="h-row"><div class="avatar">🏥</div>
    <div class="lbody"><div class="ltop"><b>${esc(h.name)}</b><span class="badge b-adopted">官方认证</span></div>
    <div class="sub" style="margin-top:3px">${esc(h.address||'')}${h.amap_rating?` · ⭐ 高德 ${h.amap_rating}`:''}</div></div>
    <button class="btn sec sm" onclick="openHospitalProfile(${h.id})">主页</button></div></div>`).join('');
}
function openHospitalRegister(){
  openModal(`
    <h3>🏥 医院官方账号认证</h3>
    <div class="sub">提交营业执照，平台后台审核通过后即可参与救助</div>
    <label class="fl">医院名称</label><input id="hName" placeholder="XX宠物医院">
    <label class="fl">统一社会信用代码 / 执照号</label><input id="hLicNo" placeholder="执照编号">
    <label class="fl">营业执照照片</label><input type="file" accept="image/*" id="hLic" onchange="hLicPrev(this)">
    <div id="hLicPrev" style="margin-top:8px"></div>
    <label class="fl">地址</label><input id="hAddr" placeholder="省市区 + 街道门牌">
    <label class="fl">联系电话</label><input id="hPhone" placeholder="电话">
    <label class="fl">医院简介</label><textarea id="hIntro" placeholder="科室、医生团队、擅长领域…"></textarea>
    <button class="btn" style="margin-top:16px" id="hReg" onclick="submitHospital()">提交认证申请</button>`);
}
function hLicPrev(input){
  const f=input.files?.[0]; if(!f) return;
  window._licFile=f; fileToDataURL(f).then(u=>document.getElementById('hLicPrev').innerHTML=`<img class="scan-preview" src="${u}">`);
}
async function submitHospital(){
  const name=document.getElementById('hName').value.trim();
  if(!name||!document.getElementById('hLicNo').value.trim()) return toast('请填写名称和执照编号');
  if(!window._licFile) return toast('请上传营业执照照片');
  busy(document.getElementById('hReg'),true,'提交中…');
  try{
    const lic=await uploadFile(window._licFile,'licenses');
    const { error } = await dbf('hospitals').insert({ name, license_no:document.getElementById('hLicNo').value.trim(),
      license_path:lic, address:document.getElementById('hAddr').value.trim(),
      phone:document.getElementById('hPhone').value.trim(), intro:document.getElementById('hIntro').value.trim(), status:'pending' });
    if(error) throw error;
    toast('已提交，等待后台审核 ✅'); closeModal(); refreshHospital();
  }catch(e){ toast('提交失败：'+(e.message||e)); busy(document.getElementById('hReg'),false); }
}
async function doCapture(rid){
  openModal(`
    <h3>✅ 上传捕捉证明</h3>
    <div class="sub">捕捉成功后，请上传现场捕捉照片作为凭证</div>
    <input type="file" accept="image/*" capture="environment" id="capFile">
    <div id="capPrev" style="margin-top:8px"></div>
    <button class="btn" style="margin-top:14px" id="capGo" onclick="submitCapture(${rid})">确认已捕捉</button>`);
  document.getElementById('capFile').onchange=async e=>{
    const f=e.target.files?.[0]; if(!f) return;
    window._capFile=await compressImage(f);
    document.getElementById('capPrev').innerHTML=`<img class="scan-preview" src="${await fileToDataURL(window._capFile)}">`;
  };
}
async function submitCapture(rid){
  if(!window._capFile) return toast('请上传捕捉照片');
  busy(document.getElementById('capGo'),true,'提交中…');
  try{
    const photo=await uploadFile(window._capFile,'captures');
    const { data, error } = await dbf('stray_reports').update({
      status:'captured', captured_by:S.user.id, captured_by_name:S.hospital.name,
      capture_photo:photo, captured_at:new Date().toISOString()
    }).eq('id',rid).select();
    if(error) throw error;
    if(!data.length) return toast('操作失败：可能已被其他医院捕捉');
    window._capFile=null; toast('捕捉成功！接下来设置救助金额 💰'); closeModal(); renderHospitalTab(); loadReports();
  }catch(e){ toast('捕捉失败：'+(e.message||e)); busy(document.getElementById('capGo'),false); }
}
function openCreateFundraiser(rid){
  openModal(`
    <h3>💰 设置救助金额</h3>
    <div class="sub">提交后由平台后台审核，审核通过即开放定向认捐通道；金额达标自动关闭</div>
    <label class="fl">救助项目名称</label><input id="frTitle" value="小动物救助项目" maxlength="20">
    <label class="fl">目标金额（元）</label><input id="frTarget" type="number" min="1" step="1" placeholder="例如 800">
    <button class="btn warn" style="margin-top:14px" id="frGo" onclick="submitFundraiser(${rid})">提交审核</button>`);
}
async function submitFundraiser(rid){
  const target=+document.getElementById('frTarget').value;
  if(!target||target<=0) return toast('请输入有效目标金额');
  busy(document.getElementById('frGo'),true,'提交中…');
  const { error } = await dbf('fundraisers').insert({ rescue_id:rid, owner_id:S.user.id,
    hospital_name:S.hospital.name, title:document.getElementById('frTitle').value.trim()||'小动物救助项目',
    target, raised:0, status:'pending_review' });
  if(error) return toast('提交失败：'+(error.message||error));
  toast('已提交后台审核 ⏳'); closeModal(); renderHospitalTab();
}
async function startTreating(rid){
  const { data, error } = await dbf('stray_reports').update({ status:'treating' }).eq('id',rid).select();
  if(error||!data.length) return toast('操作失败');
  toast('已开始救治 🩺'); renderHospitalTab();
}
function openTreatment(rid){
  openModal(`
    <h3>🩺 上传救治进展</h3>
    <div class="sub">图文或视频记录，将公开展示在救助档案中</div>
    <label class="fl">进展说明</label><textarea id="trTxt" placeholder="例如：已完成骨折复位手术，恢复良好，已能自主进食…"></textarea>
    <label class="fl">图片 / 视频（可多选）</label><input type="file" id="trFiles" multiple accept="image/*,video/*">
    <button class="btn" style="margin-top:14px" id="trGo" onclick="submitTreatment(${rid})">发布进展</button>`);
}
async function submitTreatment(rid){
  const txt=document.getElementById('trTxt').value.trim();
  if(!txt) return toast('请填写进展说明');
  busy(document.getElementById('trGo'),true,'上传中…');
  try{
    const files=[...document.getElementById('trFiles').files];
    const media=[];
    for(const f of files){ media.push(await uploadFile(f, 'treatments')); }
    const { error } = await dbf('treatments').insert({ rescue_id:rid, owner_id:S.user.id,
      hospital_name:S.hospital.name, content:txt, media });
    if(error) throw error;
    toast('救治进展已发布 ✅'); closeModal(); renderHospitalTab();
  }catch(e){ toast('发布失败：'+(e.message||e)); busy(document.getElementById('trGo'),false); }
}
function finishTreatment(rid){
  openModal(`
    <h3>救治完成 · 选择去向</h3>
    <div class="sub">领养将开放 7 天等待期，期满确认领养人；放生则回归自然</div>
    <div class="grid2" style="margin-top:14px">
      <button class="btn" onclick="setOutcome(${rid},'adoption')">🏡 开放领养（7天等待期）</button>
      <button class="btn sec" onclick="setOutcome(${rid},'release')">🌿 治愈放生</button>
    </div>`);
}
async function setOutcome(rid, kind){
  const patch={ status:'adoptable', outcome_kind:kind,
    outcome_note: kind==='adoption'?'开放领养，等待期7天':'治愈放归自然', outcome_at:new Date().toISOString() };
  if(kind==='adoption'){ patch.adopt_deadline=new Date(Date.now()+7*86400000).toISOString(); patch.adopt_status='open'; }
  const { data, error } = await dbf('stray_reports').update(patch).eq('id',rid).select();
  if(error||!data.length) return toast('操作失败');
  toast(kind==='adoption'?'已开放领养，等待期 7 天 ⏳':'放生成功，回归自然 🌿'); closeModal(); renderHospitalTab(); loadReports();
}
async function markAdopted(rid){
  const adopter=prompt('领养人姓名/联系方式：'); if(!adopter) return;
  const { data, error } = await dbf('stray_reports').update({ status:'adopted', adopt_status:'adopted', adopter }).eq('id',rid).select();
  if(error||!data.length) return toast('操作失败');
  toast('领养成功 🎉'); renderHospitalTab(); loadReports();
}
async function syncAmap(){
  let key = null;
  try{ key = (await fetch('/api/amap_key').then(r=>r.json())).key || null; }catch(e){}
  if(!key){
    key = prompt('请输入高德开放平台 Web服务 Key（保存到本服务器，所有人共用）。\n申请入口：lbs.amap.com → 控制台 → 应用管理 → 创建应用 → 添加 Key（服务平台选「Web服务」）');
    if(!key) return;
    await fetch('/api/amap_key', { method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({ key }) });
  }
  toast('正在从高德同步评分…');
  try{
    /* 由服务器代请求，绕开浏览器跨域限制 */
    const r = await fetch('/api/amap_search', {
      method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ name:S.hospital.name, address:S.hospital.address||'' })
    });
    const j = await r.json();
    if(!j.rating) return toast(j.error || '该医院暂无高德评分');
    const { error } = await dbf('hospitals').update({ amap_rating:String(j.rating) }).eq('id',S.hospital.id).select();
    if(error) return toast('同步失败：'+error.message);
    toast(`已同步高德评分 ${j.rating} ⭐`);
    S.hospital.amap_rating = String(j.rating);
    refreshHospital();
  }catch(e){ toast('同步失败：'+(e.message||'网络错误')); }
}
async function openHospitalProfile(hid){
  const { data:h } = await dbf('hospitals').select('*').eq('id',hid).maybeSingle();
  if(!h) return toast('医院不存在');
  const revs=(await dbf('reviews').select('*').eq('hospital_id',hid).order('created_at',{ascending:false}).limit(30)).data||[];
  const avg=revs.length?revs.reduce((s,r)=>s+Number(r.rating),0)/revs.length:null;
  const rescued=(await dbf('stray_reports').select('*',{count:'exact',head:true}).eq('captured_by',h.owner_id)).count||0;
  openModal(`
    <h3>🏥 ${esc(h.name)}</h3>
    <div class="ltop" style="margin:4px 0 10px"><span class="badge b-adopted">官方认证</span>${h.amap_rating?`<span class="sub">⭐ 高德评分 ${h.amap_rating}</span>`:''}</div>
    <div class="grid3" style="text-align:center;margin-bottom:10px">
      <div><div style="font-size:22px;font-weight:800">${rescued}</div><div class="sub">救助动物数</div></div>
      <div><div style="font-size:22px;font-weight:800">${avg?avg.toFixed(1):'-'}</div><div class="stars">${avg?starsOf(avg):'暂无评价'}</div></div>
      <div><div style="font-size:22px;font-weight:800">${revs.length}</div><div class="sub">评价数</div></div>
    </div>
    ${h.address?`<div class="sub">📍 ${esc(h.address)}</div>`:''}
    ${h.phone?`<div class="sub">📞 ${esc(h.phone)}</div>`:''}
    ${h.intro?`<p style="font-size:13px;margin-top:8px;line-height:1.7">${esc(h.intro)}</p>`:''}
    <div style="margin-top:14px"><b style="font-size:14px">用户评价</b>
      ${revs.length?revs.map(r=>`<div class="li"><div class="lbody"><div class="ltop"><b style="font-size:13px">${esc(r.reviewer_name)}</b><span class="stars">${starsOf(r.rating)}</span><span class="sub">${fmtTime(r.created_at)}</span></div><div style="font-size:12px">${esc(r.content||'')}</div></div></div>`).join(''):'<div class="sub" style="padding:10px 0">暂无评价</div>'}
    </div>
    ${S.user&&S.user.id!==h.owner_id?`<div class="grid2" style="margin-top:12px">
      <select id="rvStars"><option value="5">★★★★★</option><option value="4">★★★★</option><option value="3">★★★</option><option value="2">★★</option><option value="1">★</option></select>
      <button class="btn sm" onclick="submitReview(${hid})">发表评价</button></div>
      <textarea id="rvText" placeholder="说说这家医院的服务体验…" style="margin-top:8px"></textarea>`:''}`);
}
async function submitReview(hid){
  if(needLogin()) return;
  const rating=+document.getElementById('rvStars').value;
  const content=document.getElementById('rvText').value.trim();
  const name=myName();
  const { error } = await dbf('reviews').insert({ hospital_id:hid, reviewer_name:name, rating, content });
  if(error) return toast('评价失败：'+error.message);
  toast('评价成功 ⭐'); closeModal(); openHospitalProfile(hid);
}

/* ================= 我的 / 管理后台 ================= */
/* ================= 动态广场 ================= */
async function renderFeed(){
  const box=document.getElementById('feedBody'); if(!box) return;
  box.innerHTML='<div class="loading">加载动态…</div>';
  try{
    const [pR,lR,cR,rR] = await Promise.all([
      dbf('posts').select('*').order('created_at',{ascending:false}).limit(50),
      dbf('post_likes').select('*').order('created_at',{ascending:false}).limit(500),
      dbf('post_comments').select('*').order('created_at',{ascending:true}).limit(500),
      dbf('post_reposts').select('*').order('created_at',{ascending:false}).limit(500)
    ]);
    S.feed.posts=pR.data||[]; S.feed.likes=lR.data||[]; S.feed.comments=cR.data||[]; S.feed.reposts=rR.data||[];
    S.feed.hidden=pR.hidden||null;
  }catch(e){ box.innerHTML=`<div class="empty">加载失败：${esc(e.message||e)}</div>`; return; }
  renderFeedList();
  /* 若正停留在个人主页，让动态/获赞统计跟着刷新（守卫避免互相递归） */
  if(S.tab==='me' && !S._feedLoading){ try{ renderMe(); }catch(e){} }
}
/* 服务端把非好友的内容折叠了，只回一份公开摘要：这里做成一条引导加好友的提示卡 */
function visLockHTML(h){
  if(!h || !h.count) return '';
  const ppl = h.people||[];
  const names = ppl.slice(0,2).map(x=>esc(x.name||'训练家')).join('、');
  const who = names ? '来自 '+names+(ppl.length>2?' 等 '+ppl.length+' 位训练家':'')+' · ' : '';
  return `<div class="vis-lock" onclick="openFriends()">
      <div class="ic">🔒</div>
      <div class="tx"><b>还有 ${h.count} 条动态仅好友可见</b>
        <span>${who}互加好友后就能看到 TA 的动态与图鉴</span></div>
      <span class="fr-tag">去加好友 ›</span>
    </div>`;
}
function renderFeedList(){
  const box=document.getElementById('feedBody'); if(!box) return;
  const mine = S.feed.filter==='mine';
  const hid = S.feed.hidden||null;
  const hasHidden = !!(hid && hid.count);
  const list = mine ? S.feed.posts.filter(p=>p.owner_id===S.user.id) : S.feed.posts;
  const empty = hasHidden && !mine
    ? '<span class="big">🤝</span>互加好友后，就能在这里看到他们的动态'
    : '<span class="big">🌈</span>'+(mine?'你还没有发过动态，点上面分享一条吧':'还没有动态，发第一条吧！');
  box.innerHTML = `
    <div class="composer" onclick="openComposer()">
      <div class="avatar">${avHTML(myAvatar())}</div>
      <div class="ph-text">分享今天遇到的小动物…</div>
      <button class="btn sm">📷 发布</button>
    </div>
    <div class="feed-tabs">
      <button class="${!mine?'on':''}" onclick="S.feed.filter='all';renderFeedList()">🐾 全部动态</button>
      <button class="${mine?'on':''}" onclick="S.feed.filter='mine';renderFeedList()">👤 我的动态</button>
    </div>
    ${!mine?visLockHTML(hid):''}
    ${list.length?list.map(postHTML).join(''):'<div class="empty">'+empty+'</div>'}`;
  attachMedia(box);
}
function relTime(ts){
  if(!ts) return '';
  const t=new Date(ts), diff=Date.now()-t.getTime();
  if(diff<60000) return '刚刚';
  if(diff<3600000) return Math.floor(diff/60000)+'分钟前';
  if(diff<86400000) return Math.floor(diff/3600000)+'小时前';
  if(diff<172800000) return '昨天 '+String(t.getHours()).padStart(2,'0')+':'+String(t.getMinutes()).padStart(2,'0');
  return (t.getMonth()+1)+'月'+t.getDate()+'日';
}
const likesOf = pid => S.feed.likes.filter(l=>String(l.post_id)===String(pid));
const commentsOf = pid => S.feed.comments.filter(c=>String(c.post_id)===String(pid));
const repostsOf = pid => S.feed.reposts.filter(r=>String(r.post_id)===String(pid));
const likedByMe = pid => likesOf(pid).some(l=>l.owner_id===S.user.id);
function authorClick(ownerId, name, avatar){ openProfileView(ownerId, name, avatar); }

function postHTML(p){
  const likes=likesOf(p.id), cmts=commentsOf(p.id), rps=repostsOf(p.id);
  const mine = p.owner_id===S.user.id;
  const open = !!S.feed.openComments[p.id];
  const shown = open ? cmts : cmts.slice(-2);
  const photos = Array.isArray(p.photos)? p.photos : [];
  const gcls = photos.length>=3?'g3':photos.length===2?'g2':'g1';
  let quote='';
  if(p.type==='repost'){
    const ref = S.feed.posts.find(x=>String(x.id)===String(p.ref_post_id));
    quote = ref ? `<div class="pquoted" onclick="event.stopPropagation();openPostFocus(${ref.id})">
        <div class="qa">@${esc(ref.author_name||'训练家')}</div>
        <div class="qt">${esc(ref.text||'')}</div>
        ${(Array.isArray(ref.photos)?ref.photos:[]).slice(0,3).map(ph=>`<div class="qp"><img data-media="${esc(ph)}"></div>`).join('')}
      </div>`
      : `<div class="pquoted"><div class="qt sub">🔒 原动态暂不可见（可能已删除，或作者还不是你的好友）</div></div>`;
  }
  const petRef = p.pet_name ? `<div class="pet-ref" onclick="event.stopPropagation();openPetRef(${p.pet_id||0})">
      <span class="em">🐾</span><b>图鉴 · ${esc(p.pet_name)}</b><span class="sub">查看卡片 ›</span></div>` : '';
  return `<div class="post" id="post-${p.id}">
    <div class="phead" onclick="authorClick('${esc(p.owner_id)}','${esc(p.author_name||'训练家')}','${esc(p.author_avatar||'🐦')}')">
      <div class="pavatar">${avHTML(p.author_avatar||'🐦')}</div>
      <div><div class="pname">${esc(p.author_name||'训练家')}</div><div class="ptime">${relTime(p.created_at)}</div></div>
      ${mine?`<button class="pdel" title="删除" onclick="event.stopPropagation();deletePost(${p.id})">🗑</button>`:''}
    </div>
    ${p.type==='repost'?'<div class="sub" style="margin-top:8px">🔁 转发了动态</div>':''}
    ${p.text?`<div class="ptext">${esc(p.text)}</div>`:''}
    ${quote}
    ${photos.length?`<div class="pphotos ${gcls}">${photos.map(ph=>`<img data-media="${esc(ph)}" onclick="event.stopPropagation();viewMedia('${esc(ph)}')">`).join('')}</div>`:''}
    ${petRef}
    <div class="pacts">
      <button class="${likedByMe(p.id)?'on':''}" onclick="toggleLike(${p.id})">👍<span class="pv">${likes.length||''}</span></button>
      <button onclick="toggleComments(${p.id},true)">💬<span class="pv">${cmts.length||''}</span></button>
      <button onclick="openRepost(${p.id})">🔁<span class="pv">${rps.length||''}</span></button>
    </div>
    ${cmts.length?`<div class="pcomments" id="cm-${p.id}">
      ${shown.map(c=>commentHTML(c)).join('')}
      ${!open&&cmts.length>2?`<button class="cmore" onclick="toggleComments(${p.id})">查看全部 ${cmts.length} 条评论</button>`:''}
    </div>`:''}
    ${open?`<div class="cbox"><input id="cinput-${p.id}" placeholder="友善评论…" maxlength="100" onkeydown="if(event.key==='Enter')submitComment(${p.id})"><button onclick="submitComment(${p.id})">发送</button></div>`:''}
  </div>`;
}
function commentHTML(c){
  const mine = c.owner_id===S.user.id;
  return `<div class="cm">
    <div class="cav">${avHTML(c.commenter_avatar||'🐦')}</div>
    <div class="cb"><span class="cn">${esc(c.commenter_name||'训练家')}</span>${esc(c.content)}</div>
    ${mine?`<button class="cx" onclick="deleteComment(${c.post_id},${c.id})">✕</button>`:''}
  </div>`;
}
function openPetRef(pid){
  const d = S.dex.find(x=>x.id===pid);
  if(d) showCard(d.id);
  else toast('这只小伙伴的图鉴卡片不在本机数据里');
}
function toggleComments(pid, focus){
  S.feed.openComments[pid] = !S.feed.openComments[pid];
  rerenderPost(pid);
  if(focus && S.feed.openComments[pid]){
    setTimeout(()=>{ const el=document.getElementById('cinput-'+pid); if(el) el.focus(); }, 60);
  }
}
function rerenderPost(pid){
  const p = S.feed.posts.find(x=>String(x.id)===String(pid));
  const old = document.getElementById('post-'+pid);
  if(p && old){ old.outerHTML = postHTML(p); attachMedia(old.parentElement||document.body); }
}
async function toggleLike(pid){
  const me = likedByMe(pid);
  try{
    if(me){
      const { error } = await dbf('post_likes').delete().eq('post_id', pid).eq('owner_id', S.user.id);
      if(error) throw error;
      S.feed.likes = S.feed.likes.filter(l=>!(String(l.post_id)===String(pid)&&l.owner_id===S.user.id));
    }else{
      const { data, error } = await dbf('post_likes').insert({ post_id:pid, liker_name:myName(), liker_avatar:myAvatar() });
      if(error) throw error;
      if(data) S.feed.likes.push(data);
    }
    rerenderPost(pid);
  }catch(e){ toast('操作失败：'+(e.message||e)); }
}
async function submitComment(pid){
  const el=document.getElementById('cinput-'+pid);
  const txt=(el&&el.value||'').trim();
  if(!txt) return toast('想说点什么～');
  try{
    const { data, error } = await dbf('post_comments').insert({ post_id:pid, commenter_name:myName(), commenter_avatar:myAvatar(), content:txt });
    if(error) throw error;
    if(data) S.feed.comments.push(data);
    S.feed.openComments[pid]=true;
    rerenderPost(pid);
  }catch(e){ toast('评论失败：'+(e.message||e)); }
}
async function deleteComment(pid, cid){
  try{
    await dbf('post_comments').delete().eq('id', cid);
    S.feed.comments = S.feed.comments.filter(c=>c.id!==cid);
    rerenderPost(pid);
  }catch(e){ toast('删除失败'); }
}
/* 发布动态 */
let composerCtx = { photos:[] };
function openComposer(){
  composerCtx = { photos:[] };
  const pets = S.dex.map(d=>`<option value="${d.id}">${esc(d.name)}</option>`).join('');
  openModal(`
    <h3>🌈 发布动态</h3>
    <div class="sub">分享你日常遇到的小动物瞬间，大家都可以点赞、评论、转发</div>
    <label class="fl">想说的话</label>
    <textarea id="cpText" maxlength="500" placeholder="今天遇到了什么小可爱？"></textarea>
    <label class="fl">照片（最多 9 张，可选）</label>
    <input type="file" accept="image/*" multiple onchange="cpPhotos(this)">
    <div class="pphotos g3" id="cpPrev" style="margin-top:10px"></div>
    ${pets?`<label class="fl">关联图鉴精灵（可选）</label>
    <select id="cpPet"><option value="">不关联</option>${pets}</select>`:''}
    <button class="btn" style="margin-top:16px" id="cpGo" onclick="submitPost()">发布 🐾</button>`);
}
async function cpPhotos(input){
  const files=[...input.files].slice(0, 9-composerCtx.photos.length);
  for(const f of files){
    const cf=await compressImage(f);
    composerCtx.photos.push(cf);
  }
  if(input.files.length+composerCtx.photos.length>9) toast('最多 9 张，已截取前 9 张');
  renderCpPrev();
}
function renderCpPrev(){
  const box=document.getElementById('cpPrev'); if(!box) return;
  box.innerHTML = composerCtx.photos.map((f,i)=>`<div style="position:relative"><img src="" data-cpfile="${i}" style="width:100%;height:110px;object-fit:cover;border-radius:10px">
    <button class="pdel" style="position:absolute;top:4px;right:4px;background:rgba(0,0,0,.5);color:#fff;border-radius:50%;width:22px;height:22px;font-size:12px" onclick="cpRemove(${i})">✕</button></div>`).join('');
  box.querySelectorAll('[data-cpfile]').forEach(async img=>{
    img.src = await fileToDataURL(composerCtx.photos[+img.dataset.cpfile]);
  });
}
function cpRemove(i){ composerCtx.photos.splice(i,1); renderCpPrev(); }
async function submitPost(){
  const text=document.getElementById('cpText').value.trim();
  if(!text && !composerCtx.photos.length) return toast('写点什么或传张照片吧');
  const petSel=document.getElementById('cpPet');
  const petId = petSel && petSel.value ? +petSel.value : null;
  const pet = petId ? S.dex.find(x=>x.id===petId) : null;
  busy(document.getElementById('cpGo'), true, '发布中…');
  try{
    const photos=[];
    for(const f of composerCtx.photos){ photos.push(await uploadFile(f, 'posts')); }
    const { data, error } = await dbf('posts').insert({
      author_name:myName(), author_avatar:myAvatar(),
      text, photos, pet_id:petId, pet_name:pet?pet.name:null,
      type:'post', ref_post_id:null });
    if(error) throw error;
    if(data) S.feed.posts.unshift(data);
    toast('发布成功 🌈'); closeModal();
    S.feed.filter='all'; renderFeedList();
  }catch(e){ toast('发布失败：'+(e.message||e)); busy(document.getElementById('cpGo'), false); }
}
/* 转发 */
function openRepost(pid){
  const p = S.feed.posts.find(x=>x.id===pid); if(!p) return;
  openModal(`
    <h3>🔁 转发动态</h3>
    <div class="pquoted" style="cursor:default">
      <div class="qa">@${esc(p.author_name||'训练家')}</div>
      <div class="qt">${esc(p.text||'')}</div>
    </div>
    <label class="fl">说说你的想法</label>
    <textarea id="rpText" maxlength="300" placeholder="转发理由（可选）"></textarea>
    <button class="btn" style="margin-top:16px" id="rpGo" onclick="submitRepost(${p.id})">转发到我的动态</button>`);
}
async function submitRepost(pid){
  busy(document.getElementById('rpGo'), true, '转发中…');
  try{
    const text=document.getElementById('rpText').value.trim();
    const { data, error } = await dbf('posts').insert({
      author_name:myName(), author_avatar:myAvatar(),
      text, photos:[], pet_id:null, pet_name:null,
      type:'repost', ref_post_id:pid });
    if(error) throw error;
    await dbf('post_reposts').insert({ post_id:pid, reposter_name:myName() });
    if(data) S.feed.posts.unshift(data);
    const rp = await dbf('post_reposts').select('*').limit(500);
    S.feed.reposts = rp.data||[];
    toast('已转发到你的动态 🔁'); closeModal();
    S.feed.filter='all'; renderFeedList();
  }catch(e){ toast('转发失败：'+(e.message||e)); busy(document.getElementById('rpGo'), false); }
}
/* 点击转发里的原动态 → 滚动到它并展开评论 */
function openPostFocus(pid){
  switchTab('feed');
  S.feed.openComments[pid]=true;
  renderFeedList();
  setTimeout(()=>{
    const el=document.getElementById('post-'+pid);
    if(el) el.scrollIntoView({behavior:'smooth', block:'center'});
    else toast('原动态不在最近 50 条里了');
  }, 120);
}
async function deletePost(pid){
  if(!confirm('确定删除这条动态吗？')) return;
  try{
    await dbf('posts').delete().eq('id', pid);
    await dbf('post_likes').delete().eq('post_id', pid);
    await dbf('post_comments').delete().eq('post_id', pid);
    await dbf('post_reposts').delete().eq('post_id', pid);
    S.feed.posts = S.feed.posts.filter(p=>p.id!==pid);
    S.feed.likes = S.feed.likes.filter(l=>String(l.post_id)!==String(pid));
    S.feed.comments = S.feed.comments.filter(c=>String(c.post_id)!==String(pid));
    S.feed.reposts = S.feed.reposts.filter(r=>String(r.post_id)!==String(pid));
    toast('已删除'); renderFeedList();
  }catch(e){ toast('删除失败：'+(e.message||e)); }
}
/* 图片灯箱 */
function viewMedia(path){
  mediaURL(path).then(raw=>coverSrc(raw)).then(url=>{
    const lb=document.createElement('div');
    lb.className='lightbox';
    lb.innerHTML=`<img src="${url}">`;
    lb.onclick=()=>lb.remove();
    document.body.appendChild(lb);
  }).catch(()=>toast('媒体加载失败'));
}

/* ================= 个人主页 ================= */
async function renderMe(){
  const body=document.getElementById('meBody');
  if(!S.user){ body.innerHTML=`<div class="card"><div class="h-title">👤 正在进入试用模式</div><p class="sub" style="margin:8px 0 12px">无需登录，打开即用</p><button class="btn" onclick="openTrialInfo()">查看试用说明</button></div>`; return; }
  body.innerHTML='<div class="loading">加载个人主页…</div>';
  const dons=(await dbf('donations').select('*').eq('owner_id',S.user.id).order('created_at',{ascending:false}).limit(20)).data||[];
  if(!S.feed.posts.length && !S._feedLoading){ S._feedLoading=true; try{ await renderFeed(); }catch(e){} S._feedLoading=false; }
  const myPosts = S.feed.posts.filter(p=>p.owner_id===S.user.id);
  const myPostIds = new Set(myPosts.map(p=>p.id));
  const likeGot = S.feed.likes.filter(l=>myPostIds.has(String(l.post_id))||myPostIds.has(l.post_id)).length;
  const cmtGot = S.feed.comments.filter(c=>myPostIds.has(String(c.post_id))||myPostIds.has(c.post_id)).length;
  const pets = S.dex.length ? S.dex : ((await dbf('pokedex').select('*').eq('owner_id', S.user.id).order('created_at',{ascending:false}).limit(50)).data||[]);
  S.dex = pets;
  const fSum = S.friendSummary || {};
  const fCount = (fSum.friends || []).length;
  const fPending = fSum.pending_count || 0;
  const myNo = myFriendNo();
  body.innerHTML=`
    <div class="pl-hub" onclick="PLAN.openHub()">
      <span class="ic">⚖️</span>
      <div class="tx"><b>救助规范与权益中心</b>
        <span>积分 · 服务券 · 救助公示 · 档案与纪念 · 点位铭牌</span></div>
      <span class="go">›</span>
    </div>
    <div class="card fr-entry" onclick="openFriends()">
      <div class="ic">👥</div>
      <div class="tx"><b>我的好友${fCount ? ' · '+fCount+' 位' : ''}</b>
        <span>搜昵称或 8 位编号加好友${fPending ? ' · '+fPending+' 条新申请' : ''}</span></div>
      ${fPending ? '<span class="fr-badge">'+fPending+'</span>' : '<span class="fr-tag">›</span>'}
    </div>
    <div class="prof-hero ${myCover()?'has-cover':''}">
      ${coverHTML(myCover())}
      <div class="top">
        <div class="bigav">${avHTML(myAvatar())}</div>
        <div><div class="nm">${esc(myName())}</div>
          <div class="bio">${esc((S.profile&&S.profile.bio)||'这只训练家还没写简介')}</div>
          ${myNo ? `<div class="bio" style="opacity:.8;letter-spacing:1px">编号 ${esc(fmtFriendNo(myNo))}</div>` : ''}</div>
        <button class="edit" onclick="openEditProfile()">✏️ 编辑资料</button>
      </div>
      <div class="prof-stats">
        <div onclick="switchTab('pokedex')"><b>${pets.length}</b><span>精灵</span></div>
        <div onclick="switchTab('feed')"><b>${myPosts.length}</b><span>动态</span></div>
        <div onclick="switchTab('feed')"><b>${likeGot}</b><span>获赞</span></div>
        <div onclick="switchTab('feed')"><b>${cmtGot}</b><span>评论</span></div>
      </div>
    </div>
    <div class="card"><div class="h-title" style="margin-bottom:10px">🐾 我的图鉴</div>
      ${pets.length?`<div class="mypets">${pets.map(d=>`<div class="mp" onclick="showCard(${d.id})">
        <img data-media="${esc(d.cutout_path||d.photo_path||'')}"><div class="mn">${esc(d.name)}</div></div>`).join('')}</div>`
      :'<div class="sub">还没有收服精灵，去拍一只吧！</div>'}</div>
    <div class="card"><div class="h-row" style="margin-bottom:8px"><div class="h-title">🌈 我的动态</div>
      <a class="link" style="margin-left:auto" href="javascript:switchTab('feed')">去动态广场 ›</a></div>
      ${myPosts.length?myPosts.slice(0,5).map(p=>`<div class="li" style="cursor:pointer" onclick="switchTab('feed');setTimeout(()=>openPostFocus(${p.id}),150)">
        <div class="lbody"><div class="ltop"><span class="sub">${relTime(p.created_at)}</span>${p.type==='repost'?'<span class="sub">🔁 转发</span>':''}</div>
        <div style="font-size:13px;margin-top:3px;overflow:hidden;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical">${esc(p.text||'(无文字)')}</div>
        <div class="sub" style="margin-top:3px">👍 ${likesOf(p.id).length} · 💬 ${commentsOf(p.id).length} · 🔁 ${repostsOf(p.id).length}</div></div></div>`).join('')
      :'<div class="sub">还没有发过动态</div>'}</div>
    <div class="card"><div class="h-title" style="margin-bottom:8px">❤️ 我的定向认捐</div>
      ${dons.length?dons.map(d=>`<div class="li"><div class="lbody"><div class="ltop"><b style="color:var(--orange)">${money(d.amount)}</b><span class="sub">${fmtTime(d.created_at)}</span></div></div></div>`).join(''):'<div class="sub">暂无认捐记录</div>'}</div>`;
  attachMedia(body);
}
const AVATARS = ['🐦','🐱','🐶','🦊','🐼','🐹','🐰','🦉','🐢','🦌','🐧','🐸','🐳','🦔','🐨','🐻'];
let EDIT_AV = '🐦';   /* 编辑资料时暂存的头像值：emoji 或图片路径，点「保存」才生效 */
let EDIT_COVER = '';  /* 暂存的主页背景图路径，空串 = 用默认渐变背景 */

function openEditProfile(){
  const p = S.profile||{};
  EDIT_AV = p.avatar || (S.user && S.user.avatar) || '🐦';
  EDIT_COVER = p.cover || (S.user && S.user.cover) || '';
  openModal(`
    <h3>✏️ 编辑资料</h3>
    ${myFriendNo() ? `<div class="fr-me" style="margin-bottom:12px">
      <div style="flex:1; min-width:0"><div style="font-size:11px; color:var(--sub)">我的编号（固定不变，发给朋友用来加你）</div>
        <div class="no">${esc(fmtFriendNo(myFriendNo()))}</div></div>
      <button class="btn sec sm" style="width:auto; margin:0; padding:7px 12px" onclick="copyMyNo()">复制</button>
    </div>` : ''}
    <label class="fl">头像</label>
    <div class="av-edit">
      <div class="av-prev" id="avPrev"></div>
      <div class="av-ops">
        <button class="btn sec sm" id="avFromAlbum" onclick="document.getElementById('avFile').click()">📷 从相册选择</button>
        <button class="btn sec sm" onclick="resetAvatarEmoji()">↩️ 换回默认表情</button>
        <div class="sub" style="font-size:11px; line-height:1.6">支持 JPG / PNG 等，自动裁成正方形并压缩后上传</div>
      </div>
      <input type="file" id="avFile" accept="image/*" style="display:none" onchange="pickAvatarFromFile(this)">
    </div>
    <label class="fl" style="margin-top:14px">主页背景图</label>
    <div class="cv-edit">
      <div class="cv-prev" id="cvPrev"></div>
      <div class="av-ops">
        <button class="btn sec sm" id="cvFromAlbum" onclick="document.getElementById('cvFile').click()">🖼️ 设置背景图</button>
        <button class="btn sec sm" onclick="clearCover()">↩️ 恢复默认背景</button>
        <div class="sub" style="font-size:11px; line-height:1.6">建议用横图，自动压到 1200px 宽；背景图对<b style="color:var(--green)">所有成员公开可见</b>（简介、动态仍仅好友可见）</div>
      </div>
      <input type="file" id="cvFile" accept="image/*" style="display:none" onchange="pickCoverFromFile(this)">
    </div>
    <label class="fl" style="margin-top:12px">或选一个表情头像</label>
    <div class="avpick" id="avPick">${AVATARS.map(a=>`<button data-emoji="${a}" class="${a===EDIT_AV?'on':''}" onclick="pickAvatar('${a}')">${a}</button>`).join('')}</div>
    <label class="fl">昵称</label>
    <input id="pfName" maxlength="12" value="${esc(p.name||'训练家')}">
    <label class="fl">个性签名</label>
    <textarea id="pfBio" maxlength="60" placeholder="介绍一下自己吧">${esc(p.bio||'')}</textarea>
    <button class="btn" style="margin-top:16px" id="pfSave" onclick="saveProfile()">保存</button>`);
  renderAvatarPreview();
  renderCoverPreview();
}
function pickAvatar(em){ EDIT_AV = em; renderAvatarPreview(); }
function resetAvatarEmoji(){ EDIT_AV = '🐦'; renderAvatarPreview(); }
function renderAvatarPreview(){
  const el=document.getElementById('avPrev'); if(!el) return;
  el.innerHTML = avHTML(EDIT_AV);
  attachMedia(el);
  document.querySelectorAll('#avPick button').forEach(b=>b.classList.toggle('on', b.dataset.emoji===EDIT_AV));
}

/* ---- 主页背景图 ---- */
function renderCoverPreview(){
  const el=document.getElementById('cvPrev'); if(!el) return;
  el.innerHTML = EDIT_COVER
    ? `<img class="cv-img" data-media="${esc(EDIT_COVER)}" alt="背景">`
    : '<span>默认渐变背景</span>';
  attachMedia(el);
}
function clearCover(){ EDIT_COVER=''; renderCoverPreview(); }

/* 背景图：保持原比例，压到 1200px 宽（不裁正方形，横图效果最好） */
async function makeCoverFile(file){
  const url = await fileToDataURL(file);
  const img = await new Promise((res,rej)=>{ const i=new Image(); i.onload=()=>res(i); i.onerror=()=>rej(new Error('图片打不开')); i.src=url; });
  const w0=img.naturalWidth||0, h0=img.naturalHeight||0;
  if(!w0||!h0) throw new Error('图片尺寸异常');
  const k=Math.min(1, 1200/w0);
  const w=Math.max(1,Math.round(w0*k)), h=Math.max(1,Math.round(h0*k));
  const cv=document.createElement('canvas'); cv.width=w; cv.height=h;
  const cx=cv.getContext('2d');
  cx.fillStyle='#ffffff'; cx.fillRect(0,0,w,h);
  cx.drawImage(img,0,0,w,h);
  const blob=await new Promise(r=>cv.toBlob(r,'image/jpeg',.84));
  if(!blob) throw new Error('图片处理失败');
  return new File([blob],'cover.jpg',{type:'image/jpeg'});
}
async function pickCoverFromFile(input){
  const f=input.files&&input.files[0]; if(!f) return;
  if(!/^image\//.test(f.type||'')){ toast('请选择图片文件'); input.value=''; return; }
  const btn=document.getElementById('cvFromAlbum');
  busy(btn,true,'处理中…');
  try{
    const small=await makeCoverFile(f);
    const path=await uploadFile(small,'covers');
    EDIT_COVER=path; renderCoverPreview();
    toast('背景图已选好，点「保存」生效 ✅');
  }catch(e){ toast('图片处理失败：'+(e.message||e)); }
  finally{ busy(btn,false); input.value=''; }
}

/* 相册图片 → 居中裁正方形 + 压缩到 320px（白底，避免透明 PNG 变黑） */
async function makeAvatarFile(file){
  const url = await fileToDataURL(file);
  const img = await new Promise((res,rej)=>{ const i=new Image(); i.onload=()=>res(i); i.onerror=()=>rej(new Error('图片打不开')); i.src=url; });
  const sw = Math.min(img.naturalWidth||0, img.naturalHeight||0);
  if(!sw) throw new Error('图片尺寸异常');
  const side = Math.min(320, sw);
  const cv=document.createElement('canvas'); cv.width=side; cv.height=side;
  const cx=cv.getContext('2d');
  cx.fillStyle='#ffffff'; cx.fillRect(0,0,side,side);
  cx.drawImage(img, (img.naturalWidth-sw)/2, (img.naturalHeight-sw)/2, sw, sw, 0, 0, side, side);
  const blob = await new Promise(r=>cv.toBlob(r,'image/jpeg',.86));
  if(!blob) throw new Error('图片处理失败');
  return new File([blob], 'avatar.jpg', {type:'image/jpeg'});
}
async function pickAvatarFromFile(input){
  const f = input.files && input.files[0];
  if(!f) return;
  if(!/^image\//.test(f.type||'')){ toast('请选择图片文件'); input.value=''; return; }
  const btn=document.getElementById('avFromAlbum');
  busy(btn, true, '处理中…');
  try{
    const small = await makeAvatarFile(f);
    const path = await uploadFile(small, 'avatars');
    EDIT_AV = path;
    renderAvatarPreview();
    toast('头像已选好，点「保存」生效 ✅');
  }catch(e){ toast('图片处理失败：'+(e.message||e)); }
  finally{ busy(btn,false); input.value=''; }
}
async function saveProfile(){
  const name=document.getElementById('pfName').value.trim();
  if(!name) return toast('昵称不能为空');
  const avatar = EDIT_AV || (S.profile&&S.profile.avatar) || '🐦';
  const cover = EDIT_COVER || '';
  const bio=document.getElementById('pfBio').value.trim();
  busy(document.getElementById('pfSave'), true, '保存中…');
  try{
    /* 先改账号（昵称唯一性由服务端把关），再同步展示用的 profiles */
    try{
      const ar = await fetch('/api/auth/profile', {
        method:'POST', headers: authHeaders({'Content-Type':'application/json'}),
        body: JSON.stringify({ name, avatar, bio, cover })
      });
      const aj = await ar.json().catch(()=>({ error:'保存失败' }));
      if(!ar.ok) throw new Error(aj.error || '保存失败');
      S.user = aj.user || S.user;
    }catch(ae){
      /* 单机版没有账号服务：忽略网络层失败 */
      if(ae && ae.name === 'TypeError'){ /* no-op */ }
      else throw ae;
    }
    let data=null, error=null;
    if(S.profile && S.profile.id){
      const r = await dbf('profiles').update({ name, avatar, bio, cover }).eq('id', S.profile.id);
      data=(r.data||[])[0]||null; error=r.error;
    }else{
      const r = await dbf('profiles').insert({ name, avatar, bio, cover });
      data=r.data||null; error=r.error;
    }
    if(error) throw error;
    if(data) S.profile = data; else Object.assign(S.profile||{}, { name, avatar, bio, cover });
    /* 换头像后同步历史动态/评论/点赞里的头像快照，避免旧帖还挂着旧头像 */
    try{
      await dbf('posts').update({author_avatar:avatar}).eq('owner_id', S.user.id);
      await dbf('post_comments').update({commenter_avatar:avatar}).eq('owner_id', S.user.id);
      await dbf('post_likes').update({liker_avatar:avatar}).eq('owner_id', S.user.id);
    }catch(e){}
    S.feed.posts.forEach(p=>{ if(p.owner_id===S.user.id) p.author_avatar=avatar; });
    S.feed.comments.forEach(c=>{ if(c.owner_id===S.user.id) c.commenter_avatar=avatar; });
    S.feed.likes.forEach(l=>{ if(l.owner_id===S.user.id) l.liker_avatar=avatar; });
    const btn=document.getElementById('hdAuthBtn'); if(btn) btn.textContent = myName();
    toast('资料已更新 ✅'); closeModal(); renderMe(); renderFeedList();
  }catch(e){ toast('保存失败：'+(e.message||e)); busy(document.getElementById('pfSave'), false); }
}
/* ================= 好友系统 =================
   服务端 /api/friends 统一入口；身份由登录态决定，前端不传自己的 id。
   每人一个 8 位编号（friend_no）：昵称可能重复、也可能被改，编号才是精确查找的锚点。 */
async function friendAPI(action, extra){
  const payload = Object.assign({ action }, extra || {});
  const r = await fetch('/api/friends', {
    method:'POST', headers: authHeaders({'Content-Type':'application/json'}),
    body: JSON.stringify(payload)
  });
  let j = null;
  try{ j = await r.json(); }catch(e){ throw new Error('服务端返回异常（HTTP '+r.status+'）'); }
  if(r.status === 401){ setToken(''); onAuthLost(); }
  if(!r.ok) throw new Error((j && j.error) || ('请求失败 HTTP '+r.status));
  return j;
}
async function loadFriendSummary(){
  try{
    const j = await friendAPI('list');
    S.friendSummary = j;
    if(j && j.me && j.me.friend_no && S.user) S.user.friend_no = j.me.friend_no;
  }catch(e){ /* 单机版 / 断网时静默降级，不影响其它功能 */ }
}
function myFriendNo(){
  return (S.friendSummary && S.friendSummary.me && S.friendSummary.me.friend_no)
      || (S.user && S.user.friend_no) || '';
}
function fmtFriendNo(n){ return n ? '#' + n : '—'; }
function copyMyNo(){
  const n = myFriendNo();
  if(!n) return toast('编号还没生成，稍等一下');
  copyText(n, '编号已复制，发给朋友让他搜你');
}
function copyMyLink(){
  const u = S.friendSummary && S.friendSummary.share_url;
  if(u) copyText(u, '加我链接已复制，发给朋友点开就能加你');
  else copyMyNo();
}
function friendList(){ return (S.friendSummary && S.friendSummary.friends) || []; }
function friendIn(){ return (S.friendSummary && S.friendSummary.incoming) || []; }
function friendOut(){ return (S.friendSummary && S.friendSummary.outgoing) || []; }

const FRD = { tab:'search', q:'', results:null };
async function openFriends(tab){
  FRD.tab = tab || 'search';
  FRD.results = null;
  openModal('<div class="loading">加载好友…</div>');
  await loadFriendSummary();
  renderFriends();
}
function frSwitch(t){ FRD.tab = t; renderFriends(); }
function frRowHTML(u, ops){
  if(!u) return '';
  const uid = esc(u.id || '');
  return `<div class="fr-row">
    <div class="av" onclick="frOpenProfile('${uid}')">${avHTML(u.avatar || '🐦')}</div>
    <div class="info" onclick="frOpenProfile('${uid}')">
      <b>${esc(u.name || '训练家')}</b>
      <div class="no">${esc(fmtFriendNo(u.friend_no))}</div>
      ${u.bio ? `<div class="bio">${esc(u.bio)}</div>` : ''}
    </div>
    <div class="ops">${ops || ''}</div>
  </div>`;
}
function frOpenProfile(uid){
  const pool = [].concat(
    (FRD.results || []).map(x => x.user),
    friendList().map(v => v.user), friendIn().map(v => v.user), friendOut().map(v => v.user)
  );
  const u = pool.find(x => x && String(x.id) === String(uid));
  closeModal();
  openProfileView(uid, u && u.name, u && u.avatar);
}
function frResultsHTML(){
  const rs = FRD.results || [];
  if(!rs.length) return '<div class="fr-empty">没找到这个人 🐾<br>核对一下 8 位编号，或让对方把编号发给你</div>';
  return rs.map(r=>{
    const u = r.user || {};
    let ops = '';
    if(String(u.id) === String(S.user.id)) ops = '<span class="fr-tag">这是我</span>';
    else if(r.relation === 'friend') ops = '<span class="fr-tag">✅ 已是好友</span>';
    else if(r.relation === 'pending_out') ops = '<span class="fr-tag">⏳ 已发送</span>';
    else if(r.relation === 'pending_in') ops = `<button class="pri" onclick="friendHandle('${esc(r.request_id)}','accept')">同意</button>`;
    else ops = `<button class="pri" onclick="friendAdd('${esc(u.friend_no || u.id)}')">＋ 加好友</button>`;
    return frRowHTML(u, ops);
  }).join('');
}
function frPaneHTML(){
  if(FRD.tab === 'search'){
    return `<div class="fr-search">
        <input id="frQ" maxlength="20" placeholder="昵称或 8 位编号" value="${esc(FRD.q)}" onkeydown="if(event.key==='Enter')doFriendSearch()">
        <button class="btn" onclick="doFriendSearch()">搜索</button>
      </div>
      <div class="sub" style="margin-bottom:8px">精确找人用编号（如 #12345678）；昵称支持模糊搜索</div>
      ${FRD.results === null
        ? '<div class="fr-empty">输入昵称或编号，点「搜索」找人 🐾<br>把你的编号发给朋友，对方就能加你</div>'
        : frResultsHTML()}`;
  }
  if(FRD.tab === 'friends'){
    const f = friendList();
    return f.length ? f.map(v => frRowHTML(v.user,
      `<button onclick="frOpenProfile('${esc(v.user.id)}')">主页</button>
       <button class="ghost" onclick="friendRemove('${esc(v.id)}','删除好友')">删除</button>`)).join('')
      : '<div class="fr-empty">还没有好友<br>去「🔍 查找」搜昵称或编号加一个吧</div>';
  }
  const inc = friendIn(), out = friendOut();
  let h = `<div class="h-title" style="margin:4px 0 6px">收到的申请${inc.length ? ' ('+inc.length+')' : ''}</div>`;
  h += inc.length ? inc.map(v => frRowHTML(v.user,
      `<button class="pri" onclick="friendHandle('${esc(v.id)}','accept')">同意</button>
       <button class="ghost" onclick="friendHandle('${esc(v.id)}','reject')">拒绝</button>`)
      + (v.note ? `<div class="fr-note">附言：${esc(v.note)}</div>` : '')).join('')
      : '<div class="sub" style="padding:6px 0 10px">暂时没有新申请</div>';
  h += `<div class="h-title" style="margin:14px 0 6px">我发出的${out.length ? ' ('+out.length+')' : ''}</div>`;
  h += out.length ? out.map(v => frRowHTML(v.user,
      `<span class="fr-tag">⏳ 等待同意</span>
       <button class="ghost" onclick="friendRemove('${esc(v.id)}','撤回申请')">撤回</button>`)).join('')
      : '<div class="sub" style="padding:6px 0">没有待处理的申请</div>';
  return h;
}
function renderFriends(){
  const f = friendList(), inc = friendIn();
  openModal(`
    <h3>👥 好友</h3>
    <div class="fr-me">
      <div style="flex:1; min-width:0">
        <div style="font-size:11px; color:var(--sub)">我的编号 · 发给别人，对方搜这个就能找到你</div>
        <div class="no">${esc(fmtFriendNo(myFriendNo()))}</div>
      </div>
      <div style="display:flex; flex-direction:column; gap:6px; flex:none">
        <button class="btn sec sm" style="width:auto; margin:0; padding:7px 12px" onclick="copyMyNo()">复制编号</button>
        <button class="btn sec sm" style="width:auto; margin:0; padding:7px 12px" onclick="copyMyLink()">加我链接</button>
      </div>
    </div>
    <div class="fr-seg">
      <button class="${FRD.tab==='search'?'on':''}" onclick="frSwitch('search')">🔍 查找</button>
      <button class="${FRD.tab==='friends'?'on':''}" onclick="frSwitch('friends')">👥 好友 ${f.length}</button>
      <button class="${FRD.tab==='requests'?'on':''}" onclick="frSwitch('requests')">📩 申请 ${inc.length ? '<span class="fr-badge">'+inc.length+'</span>' : ''}</button>
    </div>
    <div id="frPane">${frPaneHTML()}</div>
  `);
}
async function doFriendSearch(){
  const el = document.getElementById('frQ');
  FRD.q = el ? String(el.value || '').trim() : '';
  if(!FRD.q){ FRD.results = []; renderFriends(); return; }
  try{
    const j = await friendAPI('search', { q: FRD.q });
    FRD.results = j.results || [];
  }catch(e){ toast(e.message || '搜索失败'); FRD.results = []; }
  renderFriends();
  const again = document.getElementById('frQ'); if(again) again.focus();
}
async function frRefreshSearch(){
  if(FRD.results && FRD.q){
    try{ FRD.results = (await friendAPI('search', { q: FRD.q })).results || []; }catch(e){}
  }
}
async function friendAdd(to){
  try{
    const j = await friendAPI('add', { to });
    toast(j.became_friends ? '你们已经成为好友啦 🎉' : '好友申请已发送，等对方同意');
    await loadFriendSummary();
    await frRefreshSearch();
    renderFriends();
  }catch(e){ toast(e.message || '添加失败'); }
}
async function friendHandle(id, value){
  try{
    await friendAPI('handle', { id, value });
    toast(value === 'accept' ? '已同意，成为好友 🤝' : '已拒绝');
    await loadFriendSummary();
    await frRefreshSearch();
    renderFriends();
  }catch(e){ toast(e.message || '操作失败'); }
}
async function friendRemove(id, label){
  if(!confirm('确定' + (label || '删除') + '吗？')) return;
  try{
    await friendAPI('remove', { id });
    toast('已处理');
    await loadFriendSummary();
    renderFriends();
  }catch(e){ toast(e.message || '操作失败'); }
}
/* 他人主页里的「加好友」按钮 */
async function profileHandleFriend(rid, ownerId){
  try{
    await friendAPI('handle', { id: rid, value: 'accept' });
    toast('已同意，成为好友 🤝');
    await loadFriendSummary();
    closeModal(); openProfileView(ownerId);
  }catch(e){ toast(e.message || '操作失败'); }
}
async function profileAddFriend(to, ownerId){
  try{
    const j = await friendAPI('add', { to: to || ownerId });
    toast(j.became_friends ? '你们已经成为好友啦 🎉' : '好友申请已发送，等对方同意');
    await loadFriendSummary();
    closeModal();
    openProfileView(ownerId);
  }catch(e){ toast(e.message || '添加失败'); }
}

/* 他人主页（从动态头像/昵称点进来） */
async function openProfileView(ownerId, name, avatar){
  const isMe = ownerId===S.user.id;
  openModal('<div class="loading">加载主页…</div>');
  const profR = await dbf('profiles').select('*').eq('owner_id', ownerId).maybeSingle();
  const postsR = await dbf('posts').select('*').eq('owner_id', ownerId).order('created_at',{ascending:false}).limit(20);
  const petsR = await dbf('pokedex').select('*').eq('owner_id', ownerId).order('created_at',{ascending:false}).limit(50);
  const posts = postsR.data||[], pets = petsR.data||[];
  /* 服务端折叠掉的非好友内容：只拿到条数与公开身份，正文/图片/简介一律没下发 */
  const hPosts=(postsR.hidden&&postsR.hidden.count)||0;
  const hPets =(petsR.hidden &&petsR.hidden.count )||0;
  const hProf =(profR.hidden &&profR.hidden.count )||0;
  const locked = !isMe && (hPosts+hPets+hProf)>0;
  const hp = [].concat((postsR.hidden&&postsR.hidden.people)||[],
                       (petsR.hidden&&petsR.hidden.people)||[],
                       (profR.hidden&&profR.hidden.people)||[])[0] || null;
  const prof = profR.data || { name:name||(hp&&hp.name)||'训练家',
                               avatar:avatar||(hp&&hp.avatar)||'🐦', bio:'' };
  const pidSet = new Set(posts.map(p=>String(p.id)));
  let likes=0, cmts=0;
  try{
    const lR=await dbf('post_likes').select('*').limit(500);
    likes=(lR.data||[]).filter(l=>pidSet.has(String(l.post_id))).length;
    const cR=await dbf('post_comments').select('*').limit(500);
    cmts=(cR.data||[]).filter(c=>pidSet.has(String(c.post_id))).length;
  }catch(e){}
  /* 好友关系：服务器版显示「加好友 / 同意 / 已是好友」，单机版或查不到则不显示 */
  let frBar = '';
  if(!isMe){
    try{
      const fj = await friendAPI('search', { q: String(ownerId) });
      const hit = (fj.results||[]).find(x => String(x.user && x.user.id) === String(ownerId));
      if(hit){
        const u = hit.user || {}, rel = hit.relation;
        let btn = '';
        if(rel === 'friend') btn = '<button class="btn sec" style="margin:0" disabled>✅ 已是好友</button>';
        else if(rel === 'pending_out') btn = '<button class="btn sec" style="margin:0" disabled>⏳ 申请已发送</button>';
        else if(rel === 'pending_in') btn = `<button class="btn" style="margin:0" onclick="profileHandleFriend('${esc(hit.request_id)}','${esc(ownerId)}')">🤝 同意申请</button>`;
        else btn = `<button class="btn" style="margin:0" onclick="profileAddFriend('${esc(u.friend_no||u.id)}','${esc(ownerId)}')">＋ 加好友</button>`;
        frBar = `<div style="display:flex; align-items:center; gap:8px; margin:0 0 12px">
          ${btn}<span class="sub" style="font-size:11px">编号 ${esc(fmtFriendNo(u.friend_no))}</span></div>`;
      }
    }catch(e){}
  }
  openModal(`
    <div class="prof-hero ${prof.cover?'has-cover':''}" style="margin-bottom:14px">
      ${coverHTML(prof.cover)}
      <div class="top">
        <div class="bigav">${avHTML(prof.avatar||'🐦')}</div>
        <div><div class="nm">${esc(prof.name||'训练家')}</div>
          <div class="bio">${locked?'🔒 加好友后可查看 TA 的简介':esc(prof.bio||'这只训练家还没写简介')}</div></div>
        ${isMe?'<button class="edit" onclick="closeModal();openEditProfile()">✏️ 编辑</button>':''}
      </div>
      <div class="prof-stats">
        <div><b>${pets.length+hPets}</b><span>精灵</span></div>
        <div><b>${posts.length+hPosts}</b><span>动态</span></div>
        <div><b>${locked?'🔒':likes}</b><span>获赞</span></div>
        <div><b>${locked?'🔒':cmts}</b><span>评论</span></div>
      </div>
    </div>
    ${frBar}
    ${locked?`<div class="vis-lock" style="margin-bottom:12px" onclick="openFriends()">
      <div class="ic">🔒</div>
      <div class="tx"><b>内容仅好友可见</b>
        <span>TA 有 ${hPosts} 条动态、${hPets} 只精灵；发送好友申请，对方同意后即可查看</span></div>
      <span class="fr-tag">去加好友 ›</span>
    </div>`:''}
    <div class="h-title" style="margin:4px 0 10px">🌈 TA 的动态</div>
    ${posts.length?posts.slice(0,5).map(p=>{
      const pid=String(p.id);
      const lk=(S.feed.likes||[]).filter(l=>String(l.post_id)===pid).length;
      const cm=(S.feed.comments||[]).filter(c=>String(c.post_id)===pid).length;
      const rp=(S.feed.reposts||[]).filter(r=>String(r.post_id)===pid).length;
      return `<div class="li" style="cursor:pointer" onclick="closeModal();switchTab('feed');setTimeout(()=>openPostFocus(${p.id}),150)">
        <div class="lbody"><div class="ltop"><span class="sub">${relTime(p.created_at)}</span></div>
        <div style="font-size:13px;margin-top:3px;overflow:hidden;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical">${esc(p.text||'(无文字)')}</div>
        <div class="sub" style="margin-top:3px">👍 ${lk} · 💬 ${cm} · 🔁 ${rp}</div></div></div>`;
    }).join(''):'<div class="sub">'+(locked?'加好友后可查看 TA 的动态':'TA 还没有发过动态')+'</div>'}`);
}
/* 审核功能已迁移到独立页面 admin.html（用户端不保留任何审核入口与审核能力） */

/* ================= 启动 ================= */
async function bootAuth(){
  let st = null;
  try{
    const r = await fetch('/api/auth/status', { headers: authHeaders() });
    st = await r.json();
  }catch(e){ console.warn('身份服务不可用', e); }
  if(!st){
    mountAuthGate('login');
    agErr('连接不上服务器，请确认主机已启动、手机与主机在同一 WiFi');
    return false;
  }
  AG.setup = !!st.setup;
  if(st.setup){ mountAuthGate('setup'); return false; }
  if(st.user){ S.user = st.user; AG.showing = false; return true; }
  setToken('');
  /* 扫码进来（?invite=XXXX）直接落在注册页 */
  const inv = (new URLSearchParams(location.search).get('invite') || '').toUpperCase();
  if(inv) AG.invite = inv;
  mountAuthGate(inv ? 'register' : 'login');
  return false;
}

async function startApp(){
  AG.showing = false;
  S.demo = true;
  try{ await afterLogin(); }catch(e){ console.warn(e); }
  try{ await loadFriendSummary(); }catch(e){}
  try{ refreshAll(); }catch(e){ console.warn('初始化失败', e); }
  /* 支持 ?tab=feed/me/... 直接落到某个页面（分享深链接用） */
  const qs = new URLSearchParams(location.search);
  const qtab = qs.get('tab');
  switchTab(['feed','map','community','hospital','me'].includes(qtab) ? qtab : 'pokedex');
  if(S.admin && location.hash === '#host') openHostPanel();
  if(location.hash === '#friends') openFriends();
  /* ?add=编号：打开「加我链接」后自动落到查找页并搜出对方 */
  const addNo = (qs.get('add') || '').replace(/[^0-9]/g, '').slice(0, 8);
  if(addNo){
    FRD.tab = 'search'; FRD.q = addNo; FRD.results = null;
    openModal('<div class="loading">加载好友…</div>');
    loadFriendSummary().then(()=>{ renderFriends(); doFriendSearch(); });
  }
  /* 新好友申请红点：每 30 秒刷新一次（单机版是空实现，无副作用） */
  try{
    clearInterval(window._friendTimer);
    window._friendTimer = setInterval(async ()=>{
      if(!S.user) return;
      const before = (S.friendSummary && S.friendSummary.pending_count) || 0;
      await loadFriendSummary();
      const after = (S.friendSummary && S.friendSummary.pending_count) || 0;
      if(after !== before && S.tab === 'me') renderMe();
    }, 30000);
  }catch(e){}
}

(async function(){
  const ok = await bootAuth();
  if(ok) await startApp();
})();
"""


def _read(rel):
    """外部同名文件优先（方便二次开发），没有就用内嵌版本"""
    p = os.path.join(BASE_DIR, rel)
    if not os.path.exists(p):
        return ""
    try:
        with open(p, "r", encoding="utf-8") as f:
            return f.read()
    except Exception:
        return ""


def _html_or_inline(rel, inline):
    v = _read(rel)
    return v if v.strip() else inline


# 管理审核台页面（内嵌 admin.html）
ADMIN_HTML = r"""
<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>审核台 · 现实版宝可梦</title>
<style>
*{box-sizing:border-box; -webkit-tap-highlight-color:transparent}
:root{
  --bg:#f4f5f7; --card:#fff; --line:#e3e5e8; --line2:#eef0f2;
  --ink:#1b1d21; --sub:#6b7280; --hint:#9aa1ab;
  --blue:#1f6feb; --green:#1a7f4b; --red:#c93b3b; --amber:#b45309;
  --r:10px;
}
html,body{height:100%}
body{margin:0; background:var(--bg); color:var(--ink);
  font:14px/1.55 -apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei",sans-serif}
button{font-family:inherit; cursor:pointer}
input,textarea,select{font-family:inherit}

/* ---------- 顶栏 ---------- */
.top{position:sticky; top:0; z-index:30; background:#fff; border-bottom:1px solid var(--line);
  padding:12px 20px; display:flex; align-items:center; gap:16px; flex-wrap:wrap}
.top h1{font-size:15px; margin:0; font-weight:600; letter-spacing:.2px}
.top .tagline{font-size:12px; color:var(--hint); border-left:1px solid var(--line); padding-left:16px}
.stats{margin-left:auto; display:flex; gap:8px; flex-wrap:wrap}
.stat{display:flex; align-items:baseline; gap:5px; background:var(--bg); border:1px solid var(--line);
  border-radius:8px; padding:5px 11px; font-size:12px; color:var(--sub)}
.stat b{font-size:15px; font-weight:600; color:var(--ink); font-variant-numeric:tabular-nums}
.stat.pend b{color:var(--amber)}
.stat.ok b{color:var(--green)}
.stat.bad b{color:var(--red)}
.ghost{border:1px solid var(--line); background:#fff; color:var(--sub); border-radius:8px; padding:6px 12px; font-size:12.5px}
.ghost:hover{border-color:#c9ccd1; color:var(--ink)}

/* ---------- 筛选 ---------- */
.filters{position:sticky; top:53px; z-index:29; background:rgba(244,245,247,.96); backdrop-filter:blur(6px);
  padding:10px 20px; display:flex; gap:18px; align-items:center; flex-wrap:wrap; border-bottom:1px solid var(--line)}
.fgroup{display:flex; align-items:center; gap:6px}
.flabel{font-size:12px; color:var(--hint); margin-right:2px}
.chip{border:1px solid var(--line); background:#fff; color:var(--sub); border-radius:99px;
  padding:5px 13px; font-size:12.5px; line-height:1.4; transition:.12s}
.chip:hover{border-color:#c9ccd1}
.chip.on{background:var(--ink); border-color:var(--ink); color:#fff}
.chip .n{margin-left:5px; font-variant-numeric:tabular-nums; opacity:.7}
.searchbox{margin-left:auto; display:flex; align-items:center; gap:6px; background:#fff; border:1px solid var(--line);
  border-radius:8px; padding:5px 10px}
.searchbox input{border:none; outline:none; font-size:13px; width:170px; background:transparent; color:var(--ink)}

/* ---------- 主区 ---------- */
.layout{display:grid; grid-template-columns:380px 1fr; gap:0; height:calc(100vh - 105px)}
.list{overflow-y:auto; border-right:1px solid var(--line); background:#fff}
.list-head{position:sticky; top:0; background:#fff; padding:10px 16px; font-size:12px; color:var(--hint);
  border-bottom:1px solid var(--line2); z-index:2}

/* 列表项 */
.item{padding:13px 16px 13px 14px; border-bottom:1px solid var(--line2); cursor:pointer; position:relative; transition:background .12s}
.item:hover{background:#fafbfc}
.item.on{background:#f0f5ff}
.item.on::before{content:''; position:absolute; left:0; top:0; bottom:0; width:3px; background:var(--blue)}
.item-top{display:flex; align-items:center; gap:7px; margin-bottom:5px}
.ty{font-size:11px; padding:2px 7px; border-radius:5px; font-weight:500; letter-spacing:.3px; flex:none}
.ty.hospital{background:#eaf0fb; color:#1d4ed8}
.ty.fundraiser{background:#fdf2e3; color:#b45309}
.ty.treatment{background:#e9f6ef; color:#15803d}
.st{font-size:11px; padding:2px 7px; border-radius:5px; margin-left:auto; flex:none}
.st.pending{background:#fef3e2; color:#b45309}
.st.passed{background:#e9f6ef; color:#15803d}
.st.rejected{background:#fbeaea; color:#b02525}
.item-title{font-size:13.5px; font-weight:500; line-height:1.45; margin-bottom:4px;
  display:-webkit-box; -webkit-line-clamp:2; -webkit-box-orient:vertical; overflow:hidden}
.item-meta{font-size:11.5px; color:var(--hint); display:flex; gap:8px; flex-wrap:wrap; align-items:center}
.item-thumbs{display:flex; gap:4px; margin-top:7px}
.item-thumbs img{width:44px; height:44px; object-fit:cover; border-radius:5px; background:#f0f1f3; border:1px solid var(--line2)}
.empty{padding:60px 24px; text-align:center; color:var(--hint); font-size:13px; line-height:1.9}

/* ---------- 详情 ---------- */
.detail{overflow-y:auto; padding:0}
.detail-empty{display:flex; align-items:center; justify-content:center; height:100%; color:var(--hint); font-size:13px; text-align:center; line-height:2}
.dhead{padding:20px 24px 16px; border-bottom:1px solid var(--line); background:#fff}
.dhead .row1{display:flex; align-items:center; gap:8px; margin-bottom:8px}
.dhead h2{font-size:17px; margin:0 0 6px; font-weight:600; line-height:1.4}
.dhead .meta{font-size:12.5px; color:var(--sub); display:flex; gap:14px; flex-wrap:wrap}
.dbody{padding:20px 24px 120px}
.sect{margin-bottom:22px}
.sect h3{font-size:12.5px; font-weight:600; color:var(--hint); letter-spacing:.6px; margin:0 0 10px;
  text-transform:uppercase; display:flex; align-items:center; gap:8px}
.sect h3::after{content:''; flex:1; height:1px; background:var(--line2)}
.kv{background:var(--card); border:1px solid var(--line); border-radius:var(--r); overflow:hidden}
.kv-row{display:flex; padding:10px 14px; border-bottom:1px solid var(--line2); font-size:13px; gap:14px}
.kv-row:last-child{border-bottom:none}
.kv-k{width:96px; flex:none; color:var(--sub); font-size:12.5px}
.kv-v{flex:1; word-break:break-all}
.kv-v.mono{font-family:ui-monospace,Menlo,Consolas,monospace; font-size:12.5px; letter-spacing:.2px}

.imgs{display:grid; grid-template-columns:repeat(auto-fill,minmax(132px,1fr)); gap:10px}
.imgbox{position:relative; border:1px solid var(--line); border-radius:8px; overflow:hidden; background:#f7f8f9; cursor:zoom-in}
.imgbox img{display:block; width:100%; height:132px; object-fit:cover; transition:transform .18s}
.imgbox:hover img{transform:scale(1.04)}
.imgbox .cap{position:absolute; left:0; right:0; bottom:0; background:linear-gradient(transparent,rgba(0,0,0,.62));
  color:#fff; font-size:11px; padding:14px 8px 6px}

.risk{border:1px solid #f3d6a8; background:#fffaf1; border-radius:var(--r); padding:12px 14px; margin-bottom:18px}
.risk h4{margin:0 0 8px; font-size:12.5px; color:#8a5a08; font-weight:600}
.risk ul{margin:0; padding-left:18px; font-size:12.5px; color:#7a5410; line-height:1.85}
.risk code{background:#f6e6c8; padding:1px 5px; border-radius:4px; font-size:11.5px}
.risk.clear{border-color:#cfe6d6; background:#f5fbf7}
.risk.clear h4{color:#1a7f4b}
.risk.clear p{margin:0; font-size:12.5px; color:#2c7a52}

.log{border-left:2px solid var(--line); margin-left:4px; padding-left:16px}
.log-item{position:relative; padding-bottom:14px; font-size:12.5px}
.log-item::before{content:''; position:absolute; left:-21px; top:4px; width:8px; height:8px; border-radius:50%;
  background:#fff; border:2px solid var(--line)}
.log-item.ok::before{border-color:var(--green)}
.log-item.bad::before{border-color:var(--red)}
.log-item .lt{font-weight:500; margin-bottom:2px}
.log-item .lm{color:var(--hint); font-size:11.5px}
.log-item .lr{color:var(--sub); margin-top:4px; line-height:1.7; background:#fafbfc; border:1px solid var(--line2);
  border-radius:6px; padding:7px 10px; white-space:pre-wrap}

/* 底部操作条 */
.actbar{position:fixed; bottom:0; left:380px; right:0; background:#fff; border-top:1px solid var(--line);
  padding:13px 24px; display:flex; gap:10px; align-items:center; z-index:25; box-shadow:0 -2px 12px rgba(20,30,40,.05)}
.actbar .hint{font-size:12px; color:var(--hint); margin-right:auto}
.btn{border:1px solid transparent; border-radius:8px; padding:9px 22px; font-size:13.5px; font-weight:500; transition:.12s}
.btn.pass{background:var(--green); color:#fff}
.btn.pass:hover{background:#166b3f}
.btn.reject{background:#fff; color:var(--red); border-color:#e6bcbc}
.btn.reject:hover{background:#fdf4f4; border-color:#d99c9c}
.btn:disabled{opacity:.45; cursor:not-allowed}
.btn.plain{background:#fff; color:var(--sub); border-color:var(--line)}
.btn.plain:hover{color:var(--ink)}

/* ---------- 驳回弹窗 ---------- */
.mask{position:fixed; inset:0; background:rgba(20,26,34,.42); z-index:60; display:flex; align-items:center; justify-content:center; padding:24px}
.modal{background:#fff; width:100%; max-width:720px; max-height:86vh; border-radius:14px; display:flex; flex-direction:column; overflow:hidden}
.mhead{padding:18px 22px 14px; border-bottom:1px solid var(--line)}
.mhead h3{margin:0 0 4px; font-size:15.5px; font-weight:600}
.mhead p{margin:0; font-size:12.5px; color:var(--sub)}
.mbody{overflow-y:auto; padding:16px 22px}
.group{margin-bottom:16px}
.group h4{font-size:12.5px; color:var(--hint); font-weight:600; margin:0 0 8px; letter-spacing:.4px}
.clause{display:flex; gap:10px; padding:8px 10px; border:1px solid var(--line); border-radius:8px; margin-bottom:6px;
  cursor:pointer; align-items:flex-start; transition:.12s; background:#fff}
.clause:hover{border-color:#c9ccd1; background:#fcfcfd}
.clause.sel{border-color:#e3b4b4; background:#fdf7f7}
.clause input{margin-top:3px; accent-color:var(--red); flex:none}
.clause .cc{font-size:11px; font-family:ui-monospace,monospace; color:var(--hint); flex:none; width:22px; margin-top:1px}
.clause .ct{flex:1}
.clause .cname{font-size:13px; font-weight:500; display:flex; align-items:center; gap:7px; flex-wrap:wrap}
.clause .cdesc{font-size:11.5px; color:var(--sub); margin-top:2px; line-height:1.6}
.lv{font-size:10.5px; padding:1px 6px; border-radius:4px; font-weight:500; letter-spacing:.2px}
.lv.block{background:#fbeaea; color:#b02525}
.lv.fix{background:#fef3e2; color:#b45309}
.lv.warn{background:#eef1f4; color:#5b6472}
.note{margin-top:6px}
.note label{font-size:12.5px; color:var(--sub); display:block; margin-bottom:6px}
.note textarea{width:100%; min-height:72px; border:1px solid var(--line); border-radius:8px; padding:10px 12px;
  font-size:13px; resize:vertical; outline:none; line-height:1.65}
.note textarea:focus{border-color:#c9ccd1}
.mfoot{padding:14px 22px; border-top:1px solid var(--line); display:flex; gap:10px; align-items:center; background:#fcfcfd}
.mfoot .tip{font-size:12px; color:var(--hint); margin-right:auto}

/* lightbox */
.lb{position:fixed; inset:0; background:rgba(12,14,18,.92); z-index:80; display:flex; align-items:center; justify-content:center}
.lb img{max-width:88vw; max-height:84vh; object-fit:contain; border-radius:6px}
.lb .x{position:absolute; top:18px; right:22px; background:rgba(255,255,255,.14); color:#fff; border:none;
  width:38px; height:38px; border-radius:50%; font-size:19px}
.lb .nav{position:absolute; top:50%; transform:translateY(-50%); background:rgba(255,255,255,.14); color:#fff;
  border:none; width:44px; height:64px; border-radius:8px; font-size:20px}
.lb .nav.prev{left:20px} .lb .nav.next{right:20px}
.lb .count{position:absolute; bottom:22px; left:50%; transform:translateX(-50%); color:#cfd4db; font-size:12.5px}

.toast{position:fixed; left:50%; bottom:84px; transform:translateX(-50%) translateY(8px); background:#1b1d21; color:#fff;
  padding:10px 18px; border-radius:9px; font-size:13px; opacity:0; pointer-events:none; transition:.2s; z-index:90}
.toast.on{opacity:1; transform:translateX(-50%) translateY(0)}

@media (max-width:900px){
  .layout{grid-template-columns:1fr; height:auto}
  .list{max-height:52vh; border-right:none; border-bottom:1px solid var(--line)}
  .actbar{left:0}
  .detail{min-height:60vh}
  .searchbox{display:none}
}
</style>
</head>
<body>

<div class="top">
  <h1>审核台</h1>
  <span class="tagline">医院资质 · 救治集资 · 救治动态</span>
  <div class="stats" id="stats"></div>
  <button class="ghost" onclick="reload()">刷新数据</button>
</div>

<div class="filters">
  <div class="fgroup">
    <span class="flabel">状态</span>
    <button class="chip on" data-state="pending" onclick="setState('pending')">待审核<span class="n" id="cPending"></span></button>
    <button class="chip" data-state="passed" onclick="setState('passed')">已通过<span class="n" id="cPassed"></span></button>
    <button class="chip" data-state="rejected" onclick="setState('rejected')">已驳回<span class="n" id="cRejected"></span></button>
    <button class="chip" data-state="all" onclick="setState('all')">全部<span class="n" id="cAll"></span></button>
  </div>
  <div class="fgroup">
    <span class="flabel">类型</span>
    <button class="chip on" data-type="all" onclick="setType('all')">全部</button>
    <button class="chip" data-type="hospital" onclick="setType('hospital')">医院认证</button>
    <button class="chip" data-type="fundraiser" onclick="setType('fundraiser')">救治集资</button>
    <button class="chip" data-type="treatment" onclick="setType('treatment')">救治动态</button>
  </div>
  <div class="searchbox">
    <input id="q" placeholder="搜索标题 / 提交人" oninput="renderList()">
  </div>
</div>

<div class="layout">
  <div class="list">
    <div class="list-head" id="listHead">加载中…</div>
    <div id="listBody"></div>
  </div>
  <div class="detail" id="detail">
    <div class="detail-empty">左侧选择一条记录开始审核<br><span style="font-size:12px">待审核记录会排在最前面</span></div>
  </div>
</div>

<div class="actbar" id="actbar" style="display:none"></div>
<div id="modalRoot"></div>
<div class="toast" id="toast"></div>

<script>
/* ============================================================
   一、数据层（通过 /api/query 读写主机的 data.json；仅主机可进）
   ============================================================ */
const DB_KEY = 'pk_trial_db_v1';
const IDB_NAME = 'pk_trial_media';
const TOKEN = (()=>{
  try{
    const u = new URLSearchParams(location.search).get('t');
    if(u){ localStorage.setItem('pk_token_v1', u); return u; }
    return localStorage.getItem('pk_token_v1') || '';
  }catch(e){ return ''; }
})();
const ADMIN_TABLES = ['hospitals','fundraisers','treatments','stray_reports','audit_logs'];

async function apiQuery(q){
  const r = await fetch('/api/query', {
    method:'POST',
    headers:{'Content-Type':'application/json','Authorization':'Bearer '+TOKEN},
    body: JSON.stringify(q)
  });
  const j = await r.json().catch(()=>({ error:'服务端无响应' }));
  if(!r.ok) throw new Error(j.error || ('HTTP '+r.status));
  return j;
}

async function loadDB(){
  const rows = {};
  await Promise.all(ADMIN_TABLES.map(async t=>{
    try{
      const j = await apiQuery({ table:t, op:'select', filters:[] });
      rows[t] = j.data || [];
    }catch(e){ rows[t] = []; }
  }));
  return { rows };
}
function saveDB(){ /* 写入已改为逐条提交到服务端 */ }
function idbGet(key){
  return new Promise((res,rej)=>{
    const r = indexedDB.open(IDB_NAME, 1);
    r.onupgradeneeded = ()=>{ const d=r.result; if(!d.objectStoreNames.contains('files')) d.createObjectStore('files'); };
    r.onsuccess = ()=>{
      const d = r.result;
      if(!d.objectStoreNames.contains('files')) return res(null);
      const tx = d.transaction('files','readonly');
      const g = tx.objectStore('files').get(key);
      g.onsuccess = ()=>res(g.result || null);
      g.onerror = ()=>rej(g.error);
    };
    r.onerror = ()=>rej(r.error);
  });
}
const mediaCache = new Map();
async function mediaURL(path){
  if(!path) return null;
  if(/^data:/i.test(path)) return path;
  if(/^https?:/i.test(path)) return path;
  if(path.startsWith('local://')){
    if(mediaCache.has(path)) return mediaCache.get(path);
    const blob = await idbGet(path.slice(8));
    if(!blob) return null;
    const url = URL.createObjectURL(blob);
    mediaCache.set(path, url);
    return url;
  }
  return path;
}
function mediaKind(path){
  if(!path) return '';
  if(/\.(mp4|mov|webm|m4v)$/i.test(path)) return 'video';
  return 'image';
}

/* ============================================================
   二、参考规范条款（依据抖音社区自律公约 / 医疗健康内容规范
        / 公益募捐相关规则整理，非官方原文，按内部审核口径使用）
   ============================================================ */
const CLAUSE_GROUPS = [
  {
    key:'qual', title:'A · 主体与资质',
    items:[
      { code:'A1', lv:'block', name:'证照缺失或无法辨认',
        desc:'营业执照/动物诊疗许可证缺失，或照片模糊、裁切、反光、遮盖关键信息，无法核验证照编号与有效期。' },
      { code:'A2', lv:'block', name:'主体信息不一致',
        desc:'证照登记名称与提交的医院名称、收款账户主体不一致，或存在借用、挂靠资质嫌疑。' },
      { code:'A3', lv:'block', name:'经营范围不含动物诊疗',
        desc:'执照经营范围未包含动物诊疗/宠物医疗服务，不具备开展救治的主体资格。' },
      { code:'A4', lv:'block', name:'证件疑似伪造或已过期',
        desc:'证件存在拼接、涂改、PS 痕迹，或有效期已届满、年检信息缺失。' },
      { code:'A5', lv:'fix', name:'联系方式无法核验',
        desc:'联系电话空号、非本地号段，或与执照登记信息不符，需补充可核验的联系方式。' }
    ]
  },
  {
    key:'med', title:'B · 医疗内容与图片',
    items:[
      { code:'B1', lv:'block', name:'血腥伤口未处理',
        desc:'开放性伤口、手术切口、大量血迹等特写未经遮挡或打码，易引起强烈不适。' },
      { code:'B2', lv:'block', name:'展示虐待或伤害过程',
        desc:'出现殴打、踩踏、烫伤、捕兽夹等伤害过程画面，或对受伤过程进行展示性描述。' },
      { code:'B3', lv:'block', name:'引人不适画面',
        desc:'尸体、濒死状态、寄生虫、腐坏组织等特写，超出必要医疗记录范围。' },
      { code:'B4', lv:'fix', name:'非医疗必要的强制保定',
        desc:'动物被绳索、胶带、器械过度束缚，且非手术或检查所必需，需补充说明必要性。' },
      { code:'B5', lv:'block', name:'疑似摆拍或人为致伤',
        desc:'伤情与描述不符、存在人为制造伤情的迹象，或同一动物反复出现"受伤—募捐"循环。' },
      { code:'B6', lv:'warn', name:'夸大疗效或绝对化表述',
        desc:'使用"包治""百分百治愈""最权威"等绝对化、承诺性用语，建议修改后再发布。' }
    ]
  },
  {
    key:'fund', title:'C · 募捐与资金',
    items:[
      { code:'C1', lv:'block', name:'金额与病情明显不符',
        desc:'募捐目标金额显著高于病历、诊断证明或医院报价单所列费用，且无合理解释。' },
      { code:'C2', lv:'fix', name:'缺少费用凭证',
        desc:'未提供诊断证明、费用清单、治疗方案报价等任一凭证，无法判断金额合理性。' },
      { code:'C3', lv:'block', name:'收款账户异常',
        desc:'使用个人账户收款，或收款账户与认证医院主体不一致，存在资金安全风险。' },
      { code:'C4', lv:'block', name:'同一病例重复募捐',
        desc:'同一救助档案已有进行中或已完成的募捐，仍再次发起，或拆分金额多次发起。' },
      { code:'C5', lv:'block', name:'承诺回报诱导捐赠',
        desc:'以返现、抽奖、赠品、曝光引流等回报方式诱导捐赠，不属于公益募捐范畴。' },
      { code:'C6', lv:'block', name:'已达标仍继续募捐',
        desc:'募捐金额已达到或超过目标，通道未关闭仍继续收款。' }
    ]
  },
  {
    key:'safe', title:'D · 内容与信息安全',
    items:[
      { code:'D1', lv:'block', name:'站外引流',
        desc:'图片或文字中出现微信号、二维码、私人电话、外部链接、群号等站外联系方式。' },
      { code:'D2', lv:'block', name:'泄露他人隐私',
        desc:'出现可识别的人脸、门牌号、车牌、身份证件、病历姓名等个人信息，未做遮挡。' },
      { code:'D3', lv:'fix', name:'涉嫌侵犯著作权',
        desc:'使用他人拍摄的照片、影视截图、品牌 Logo 等，未获得授权且非必要使用。' },
      { code:'D4', lv:'block', name:'涉及保护动物或野生动物交易',
        desc:'涉及国家重点保护野生动物的捕捉、买卖、饲养，或野生动物制品交易。' },
      { code:'D5', lv:'block', name:'违法违规或违禁内容',
        desc:'涉及赌博、色情、违禁药品、管制器具、虚假医疗广告等违法违规内容。' }
    ]
  },
  {
    key:'info', title:'E · 信息完整性',
    items:[
      { code:'E1', lv:'fix', name:'关键信息缺失',
        desc:'缺少动物当前状态、伤情描述、所在位置、发现时间等关键信息，无法判断救助真实性。' },
      { code:'E2', lv:'block', name:'图文不符',
        desc:'照片与文字描述明显不是同一只动物、同一处伤情，或图片与所述病例无关。' },
      { code:'E3', lv:'fix', name:'时间线矛盾',
        desc:'治疗记录时间早于救助时间、抓捕时间晚于手术时间等逻辑冲突，需核实。' }
    ]
  }
];
const ALL_CLAUSES = CLAUSE_GROUPS.flatMap(g=>g.items.map(i=>({...i, group:g.title})));
const clauseByCode = c => ALL_CLAUSES.find(x=>x.code===c);
const LV_TEXT = { block:'阻断', fix:'需补正', warn:'提醒' };

/* ============================================================
   三、把三张表归一成"审核单"
   ============================================================ */
const TYPE_META = {
  hospital:{ label:'医院认证', cls:'hospital' },
  fundraiser:{ label:'救治集资', cls:'fundraiser' },
  treatment:{ label:'救治动态', cls:'treatment' }
};
const STATE_META = {
  pending:{ label:'待审核', cls:'pending' },
  passed:{ label:'已通过', cls:'passed' },
  rejected:{ label:'已驳回', cls:'rejected' }
};

let DB = null;
let ITEMS = [];
let curState = 'pending';
let curType = 'all';
let curId = null;   /* `${type}:${id}` */

function fmtTime(iso){
  if(!iso) return '—';
  const d = new Date(iso);
  if(isNaN(d)) return String(iso);
  const p = n=>String(n).padStart(2,'0');
  return `${d.getFullYear()}-${p(d.getMonth()+1)}-${p(d.getDate())} ${p(d.getHours())}:${p(d.getMinutes())}`;
}
function ago(iso){
  const t = new Date(iso).getTime();
  if(!t) return '';
  const m = Math.floor((Date.now()-t)/60000);
  if(m < 1) return '刚刚';
  if(m < 60) return m+' 分钟前';
  if(m < 1440) return Math.floor(m/60)+' 小时前';
  return Math.floor(m/1440)+' 天前';
}
function money(n){ return '¥' + Number(n||0).toLocaleString('zh-CN'); }

function stateOf(type, row){
  if(type==='hospital') return row.status==='approved' ? 'passed' : row.status==='rejected' ? 'rejected' : 'pending';
  if(type==='fundraiser') return (row.status==='active'||row.status==='closed') ? 'passed' : row.status==='rejected' ? 'rejected' : 'pending';
  const s = row.audit_status || 'pending';   /* 救治动态：新字段，旧数据视为待审 */
  return s==='approved' ? 'passed' : s==='rejected' ? 'rejected' : 'pending';
}

function buildItems(){
  const rows = DB.rows || {};
  const reps = rows.stray_reports || [];
  const trs = rows.treatments || [];
  const logs = rows.audit_logs || [];
  const out = [];

  (rows.hospitals||[]).forEach(h=>{
    out.push({
      key:'hospital:'+h.id, type:'hospital', id:h.id, row:h,
      title: h.name || '（未命名医院）',
      by: h.owner_id || '—',
      at: h.created_at,
      state: stateOf('hospital', h),
      extra: h.license_no ? '执照 ' + h.license_no : '',
      images: h.license_path ? [{ path:h.license_path, label:'营业执照' }] : [],
      logs: logs.filter(l=>l.target_type==='hospital' && String(l.target_id)===String(h.id))
    });
  });

  (rows.fundraisers||[]).forEach(f=>{
    const rep = reps.find(r=>String(r.id)===String(f.rescue_id)) || null;
    const trt = trs.filter(t=>String(t.rescue_id)===String(f.rescue_id));
    const images = [];
    if(rep && rep.photo_path) images.push({ path:rep.photo_path, label:'求助现场照' });
    if(rep && rep.capture_photo) images.push({ path:rep.capture_photo, label:'捕捉凭证' });
    trt.forEach((t,i)=>(t.media||[]).forEach((m,j)=>images.push({ path:m, label:`治疗记录 ${i+1}-${j+1}` })));
    out.push({
      key:'fundraiser:'+f.id, type:'fundraiser', id:f.id, row:f,
      title: f.title || '（未命名集资）',
      by: f.hospital_name || f.owner_id || '—',
      at: f.created_at,
      state: stateOf('fundraiser', f),
      extra: `${money(f.target)} · 已筹 ${money(f.raised)}`,
      images, rep, treatments: trt,
      logs: logs.filter(l=>l.target_type==='fundraiser' && String(l.target_id)===String(f.id))
    });
  });

  (rows.treatments||[]).forEach(t=>{
    const rep = reps.find(r=>String(r.id)===String(t.rescue_id)) || null;
    out.push({
      key:'treatment:'+t.id, type:'treatment', id:t.id, row:t,
      title: (t.content||'（无内容）').slice(0,42),
      by: t.hospital_name || t.owner_id || '—',
      at: t.created_at,
      state: stateOf('treatment', t),
      extra: ((t.media||[]).length ? (t.media.length)+' 个附件' : '无附件'),
      images: (t.media||[]).map((m,i)=>({ path:m, label:'动态附件 '+(i+1) })),
      rep,
      logs: logs.filter(l=>l.target_type==='treatment' && String(l.target_id)===String(t.id))
    });
  });

  out.sort((a,b)=>{
    const pa = a.state==='pending'?0:1, pb = b.state==='pending'?0:1;
    if(pa!==pb) return pa-pb;
    return new Date(b.at||0) - new Date(a.at||0);
  });
  return out;
}

/* ============================================================
   四、渲染
   ============================================================ */
async function render(){
  try{
    DB = await loadDB();
  }catch(e){
    DB = { rows:{} };
    toast('读取数据失败：' + (e.message || e));
  }
  ITEMS = buildItems();
  renderStats();
  renderList();
  if(curId){
    const it = ITEMS.find(x=>x.key===curId);
    if(it) renderDetail(it); else { curId=null; renderDetail(null); }
  } else {
    renderDetail(null);
  }
}
function renderStats(){
  const pend = ITEMS.filter(i=>i.state==='pending').length;
  const pass = ITEMS.filter(i=>i.state==='passed').length;
  const rej  = ITEMS.filter(i=>i.state==='rejected').length;
  const byType = t => ITEMS.filter(i=>i.type===t && i.state==='pending').length;
  document.getElementById('stats').innerHTML = `
    <div class="stat pend"><b>${pend}</b>待审核</div>
    <div class="stat"><b>${byType('hospital')}</b>医院</div>
    <div class="stat"><b>${byType('fundraiser')}</b>集资</div>
    <div class="stat"><b>${byType('treatment')}</b>动态</div>
    <div class="stat ok"><b>${pass}</b>已通过</div>
    <div class="stat bad"><b>${rej}</b>已驳回</div>`;
  const set = (id,n)=>{ const el=document.getElementById(id); if(el) el.textContent = n; };
  set('cPending', pend); set('cPassed', pass); set('cRejected', rej); set('cAll', ITEMS.length);
}
function setState(s){
  curState = s;
  document.querySelectorAll('[data-state]').forEach(b=>b.classList.toggle('on', b.dataset.state===s));
  renderList();
}
function setType(t){
  curType = t;
  document.querySelectorAll('[data-type]').forEach(b=>b.classList.toggle('on', b.dataset.type===t));
  renderList();
}
function filtered(){
  const q = (document.getElementById('q').value||'').trim().toLowerCase();
  return ITEMS.filter(i=>{
    if(curState!=='all' && i.state!==curState) return false;
    if(curType!=='all' && i.type!==curType) return false;
    if(q && !(i.title+' '+i.by).toLowerCase().includes(q)) return false;
    return true;
  });
}
function renderList(){
  const list = filtered();
  document.getElementById('listHead').textContent =
    `${list.length} 条记录 · ${STATE_META[curState].label}${curType!=='all'?' · '+TYPE_META[curType].label:''}`;
  const box = document.getElementById('listBody');
  if(!list.length){
    const noData = !ITEMS.length;
    box.innerHTML = `<div class="empty">${noData
      ? '还没有任何提交记录<br><span style="font-size:12px">回到主程序，用医院账号提交一次认证或集资试试</span>'
      : '当前筛选条件下没有记录'}</div>`;
    return;
  }
  box.innerHTML = list.map(i=>{
    const t = TYPE_META[i.type], s = STATE_META[i.state];
    const thumbs = i.images.slice(0,3).map(im=>`<img data-src="${esc(im.path)}" alt="">`).join('');
    return `<div class="item ${i.key===curId?'on':''}" onclick="openItem('${i.key}')">
      <div class="item-top">
        <span class="ty ${t.cls}">${t.label}</span>
        <span class="st ${s.cls}">${s.label}</span>
      </div>
      <div class="item-title">${esc(i.title)}</div>
      <div class="item-meta">
        <span>${esc(i.by)}</span>
        <span>${fmtTime(i.at)}</span>
        ${i.extra?`<span>${esc(i.extra)}</span>`:''}
      </div>
      ${thumbs?`<div class="item-thumbs">${thumbs}</div>`:''}
    </div>`;
  }).join('');
  hydrateThumbs(box);
}
async function hydrateThumbs(root){
  for(const img of root.querySelectorAll('img[data-src]')){
    const p = img.dataset.src;
    try{
      const url = await mediaURL(p);
      if(url) img.src = url;
    }catch(e){}
    img.removeAttribute('data-src');
  }
}
function esc(s){
  return String(s==null?'':s).replace(/[&<>"']/g, c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
}

/* ---------- 详情 ---------- */
function openItem(key){
  curId = key;
  const it = ITEMS.find(x=>x.key===key);
  renderList();
  renderDetail(it);
}
function kvRow(k, v, mono){
  if(v===undefined || v===null || v==='') v = '—';
  return `<div class="kv-row"><div class="kv-k">${esc(k)}</div><div class="kv-v ${mono?'mono':''}">${esc(v)}</div></div>`;
}
function renderDetail(it){
  const d = document.getElementById('detail');
  const bar = document.getElementById('actbar');
  if(!it){
    d.innerHTML = '<div class="detail-empty">左侧选择一条记录开始审核<br><span style="font-size:12px">待审核记录会排在最前面</span></div>';
    bar.style.display = 'none';
    return;
  }
  const t = TYPE_META[it.type], s = STATE_META[it.state];
  const row = it.row;
  let body = '';

  /* 自动风险提示 */
  body += riskPanel(it);

  if(it.type==='hospital'){
    body += `<div class="sect"><h3>提交信息</h3><div class="kv">
      ${kvRow('医院名称', row.name)}
      ${kvRow('执照编号', row.license_no, true)}
      ${kvRow('地址', row.address)}
      ${kvRow('联系电话', row.phone, true)}
      ${kvRow('简介', row.intro)}
      ${kvRow('提交人 ID', row.owner_id, true)}
      ${kvRow('提交时间', fmtTime(row.created_at))}
      ${kvRow('当前状态', s.label)}
    </div></div>`;
  }
  if(it.type==='fundraiser'){
    body += `<div class="sect"><h3>募捐信息</h3><div class="kv">
      ${kvRow('集资标题', row.title)}
      ${kvRow('发起医院', row.hospital_name)}
      ${kvRow('目标金额', money(row.target))}
      ${kvRow('已筹金额', money(row.raised))}
      ${kvRow('关联救助编号', '#'+row.rescue_id, true)}
      ${kvRow('提交时间', fmtTime(row.created_at))}
      ${kvRow('当前状态', s.label)}
    </div></div>`;
    if(it.rep){
      body += `<div class="sect"><h3>关联求助 / 病例资料</h3><div class="kv">
        ${kvRow('求助人', it.rep.reporter_name || it.rep.owner_id)}
        ${kvRow('情况描述', it.rep.description)}
        ${kvRow('位置', it.rep.lat ? (+it.rep.lat).toFixed(5)+', '+(+it.rep.lng).toFixed(5) : '—', true)}
        ${kvRow('求助时间', fmtTime(it.rep.created_at))}
        ${kvRow('救助状态', it.rep.status)}
        ${kvRow('捕捉医院', it.rep.captured_by_name)}
        ${kvRow('捕捉时间', fmtTime(it.rep.captured_at))}
      </div></div>`;
    }
    if(it.treatments && it.treatments.length){
      body += `<div class="sect"><h3>治疗记录（${it.treatments.length}）</h3><div class="kv">
        ${it.treatments.map((tr,i)=>`<div class="kv-row"><div class="kv-k">${fmtTime(tr.created_at)}</div>
          <div class="kv-v">${esc(tr.content)}${(tr.media||[]).length?`<div style="color:var(--hint);font-size:11.5px;margin-top:3px">含 ${tr.media.length} 个附件</div>`:''}</div></div>`).join('')}
      </div></div>`;
    }else{
      body += `<div class="sect"><h3>治疗记录</h3><div class="kv"><div class="kv-row"><div class="kv-v" style="color:var(--hint)">暂无治疗记录 —— 金额依据需靠费用凭证核验</div></div></div></div>`;
    }
  }
  if(it.type==='treatment'){
    body += `<div class="sect"><h3>动态内容</h3><div class="kv">
      ${kvRow('发布医院', row.hospital_name)}
      ${kvRow('正文', row.content)}
      ${kvRow('关联救助编号', '#'+row.rescue_id, true)}
      ${kvRow('发布时间', fmtTime(row.created_at))}
      ${kvRow('当前状态', s.label)}
    </div></div>`;
    if(it.rep){
      body += `<div class="sect"><h3>关联求助</h3><div class="kv">
        ${kvRow('求助人', it.rep.reporter_name || it.rep.owner_id)}
        ${kvRow('情况描述', it.rep.description)}
      </div></div>`;
    }
  }

  /* 图片 */
  body += `<div class="sect"><h3>原始上传图片（${it.images.length}）</h3>${
    it.images.length
      ? `<div class="imgs" id="imgGrid">${it.images.map((im,idx)=>`
          <div class="imgbox" onclick="openLB('${it.key}',${idx})">
            <img data-full="${esc(im.path)}" alt="${esc(im.label)}">
            <div class="cap">${esc(im.label)}</div>
          </div>`).join('')}</div>`
      : `<div class="kv"><div class="kv-row"><div class="kv-v" style="color:var(--hint)">该记录没有任何图片凭证</div></div></div>`
  }</div>`;

  /* 审核历史 */
  body += `<div class="sect"><h3>审核记录（${it.logs.length}）</h3>${
    it.logs.length
      ? `<div class="log">${it.logs.slice().sort((a,b)=>new Date(b.created_at)-new Date(a.created_at)).map(l=>`
          <div class="log-item ${l.result==='passed'?'ok':'bad'}">
            <div class="lt">${l.result==='passed'?'通过':'驳回'}</div>
            <div class="lm">${fmtTime(l.created_at)} · 审核人 ${esc(l.reviewer||'—')}</div>
            ${l.reason?`<div class="lr">${esc(l.reason)}</div>`:''}
          </div>`).join('')}</div>`
      : `<div class="kv"><div class="kv-row"><div class="kv-v" style="color:var(--hint)">还没有审核记录</div></div></div>`
  }</div>`;

  d.innerHTML = `
    <div class="dhead">
      <div class="row1"><span class="ty ${t.cls}">${t.label}</span><span class="st ${s.cls}">${s.label}</span></div>
      <h2>${esc(it.title)}</h2>
      <div class="meta">
        <span>提交人：${esc(it.by)}</span>
        <span>${fmtTime(it.at)}（${ago(it.at)}）</span>
        <span>编号 ${esc(it.key)}</span>
      </div>
    </div>
    <div class="dbody">${body}</div>`;

  for(const img of d.querySelectorAll('img[data-full]')){
    const p = img.dataset.full;
    mediaURL(p).then(u=>{ if(u) img.src = u; }).catch(()=>{});
  }
  /* 操作条 */
  bar.style.display = 'flex';
  bar.innerHTML = `<span class="hint">${it.state==='pending'
      ? '审核结论会立即写入本地数据，并生成一条不可编辑的审核记录'
      : '这条记录已审核过，可以重新审核覆盖结论（历史记录会保留）'}</span>
    <button class="btn reject" onclick="openReject()">驳回</button>
    <button class="btn pass" onclick="doPass()">通过</button>`;
}

/* 自动风险提示：把能用规则判断的问题先摆出来 */
function riskPanel(it){
  const risks = [];
  const row = it.row;
  if(!it.images.length) risks.push('该记录<b>没有任何图片凭证</b>，无法核验真实性（对应 E1）');
  if(it.type==='hospital'){
    const lic = String(row.license_no||'');
    if(!row.license_path) risks.push('未上传营业执照照片（对应 A1）');
    if(lic && (lic.length < 15 || lic.length > 20)) risks.push(`执照编号长度为 ${lic.length} 位，与 18 位统一社会信用代码格式不符（对应 A4）`);
    if(!row.phone) risks.push('未填写联系电话（对应 A5）');
    else if(!/^[0-9-+\s]{7,}$/.test(String(row.phone))) risks.push('联系电话格式异常（对应 A5）');
  }
  if(it.type==='fundraiser'){
    const cents = Number(row.target||0);
    if(cents >= 5000) risks.push(`目标金额 ${money(cents)} 超过 5000 元，需费用清单/报价单佐证（对应 C1、C2）`);
    if(!(it.treatments||[]).length) risks.push('没有任何治疗记录，金额缺少病情依据（对应 C2）');
    const same = (DB.rows.fundraisers||[]).filter(f=>String(f.rescue_id)===String(row.rescue_id) && String(f.id)!==String(row.id));
    const dup = same.filter(f=>f.status==='active' || f.status==='closed');
    if(dup.length) risks.push(`同一救助已有 ${dup.length} 条进行中/已完成的募捐，疑似重复募捐（对应 C4）`);
    if(Number(row.raised||0) >= Number(row.target||0) && row.status==='active') risks.push('已筹金额已达目标仍处于集资中（对应 C6）');
    if(Number(row.target||0) <= 0) risks.push('目标金额无效（对应 C1）');
  }
  if(it.type==='treatment'){
    const txt = String(row.content||'');
    if(txt.length < 15) risks.push('正文过短，关键信息不足（对应 E1）');
    if(/(微信|vx|VX|加我|二维码|扫码|qq|QQ)/.test(txt)) risks.push('正文疑似含站外联系方式（对应 D1）');
    if(/(包治|百分百|100%|最权威|第一)/.test(txt)) risks.push('正文含绝对化/承诺性用语（对应 B6）');
    if(row.rescue_id && it.rep && row.created_at && it.rep.created_at &&
       new Date(row.created_at) < new Date(it.rep.created_at)) risks.push('发布时间早于关联求助时间，时间线矛盾（对应 E3）');
  }
  const desc = String(it.rep && it.rep.description || row.description || '');
  if(desc && desc.length < 12) risks.push('描述字数过少，关键信息可能缺失（对应 E1）');
  if(/(微信|vx|加我|扫码|二维码)/i.test(desc)) risks.push('描述中疑似含站外引流信息（对应 D1）');

  if(!risks.length) return `<div class="risk clear"><h4>自动预检</h4><p>未发现规则可判定的风险项，仍需人工核对图片与凭证。</p></div>`;
  return `<div class="risk"><h4>自动预检发现 ${risks.length} 项需关注</h4><ul>${risks.map(r=>`<li>${r}</li>`).join('')}</ul></div>`;
}

/* ============================================================
   五、审核动作
   ============================================================ */
function nowISO(){ return new Date().toISOString(); }
function curItem(){ return ITEMS.find(x=>x.key===curId) || null; }

function doPass(){
  const it = curItem(); if(!it) return;
  const msg = it.state==='pending'
    ? `确认通过「${it.title}」？\n\n通过后该记录会对用户端可见${it.type==='fundraiser'?'，集资通道立即开放':''}。`
    : `这条记录已经审核过（${STATE_META[it.state].label}），确认重新判定为通过？`;
  if(!confirm(msg)) return;
  applyReview(it, 'passed', '', []);
}

function openReject(){
  const it = curItem(); if(!it) return;
  const html = `
    <div class="mask" onclick="if(event.target===this)closeModal()">
      <div class="modal">
        <div class="mhead">
          <h3>驳回 · ${esc(it.title)}</h3>
          <p>勾选违反的规范条款（至少一条），驳回原因会回传给提交方</p>
        </div>
        <div class="mbody">
          ${CLAUSE_GROUPS.map(g=>`
            <div class="group">
              <h4>${g.title}</h4>
              ${g.items.map(c=>`
                <label class="clause" id="cl_${c.code}">
                  <input type="checkbox" value="${c.code}" onchange="toggleClause(this)">
                  <span class="cc">${c.code}</span>
                  <span class="ct">
                    <span class="cname">${esc(c.name)}<span class="lv ${c.lv}">${LV_TEXT[c.lv]}</span></span>
                    <span class="cdesc">${esc(c.desc)}</span>
                  </span>
                </label>`).join('')}
            </div>`).join('')}
          <div class="note">
            <label>补充说明（选填，会拼在条款后一起回传）</label>
            <textarea id="rjNote" placeholder="例如：请重新拍摄营业执照，需能看清统一社会信用代码与有效期"></textarea>
          </div>
        </div>
        <div class="mfoot">
          <span class="tip" id="rjTip">尚未选择条款</span>
          <button class="btn plain" onclick="closeModal()">取消</button>
          <button class="btn reject" id="rjGo" onclick="submitReject()" disabled>确认驳回</button>
        </div>
      </div>
    </div>`;
  document.getElementById('modalRoot').innerHTML = html;
}
function toggleClause(cb){
  cb.closest('.clause').classList.toggle('sel', cb.checked);
  const picked = [...document.querySelectorAll('.mbody input[type=checkbox]:checked')].map(x=>x.value);
  const tip = document.getElementById('rjTip');
  const go = document.getElementById('rjGo');
  const blocking = picked.some(c=>(clauseByCode(c)||{}).lv==='block');
  tip.textContent = picked.length
    ? `已选 ${picked.length} 条${blocking?' · 含阻断级':''}`
    : '尚未选择条款';
  go.disabled = picked.length === 0;
  go.textContent = blocking ? '确认驳回（阻断级）' : '确认驳回';
}
function closeModal(){ document.getElementById('modalRoot').innerHTML = ''; }

function submitReject(){
  const it = curItem(); if(!it) return;
  const picked = [...document.querySelectorAll('.mbody input[type=checkbox]:checked')].map(x=>x.value);
  if(!picked.length) return toast('请至少勾选一条违规条款');
  const note = document.getElementById('rjNote').value.trim();
  const lines = picked.map(c=>{
    const cl = clauseByCode(c);
    return `【${cl.code} ${cl.name}】${cl.desc}`;
  });
  const reason = lines.join('\n') + (note ? `\n补充说明：${note}` : '');
  closeModal();
  applyReview(it, 'rejected', reason, picked);
}

async function applyReview(it, result, reason, clauses){
  const now = nowISO();
  const log = {
    target_type: it.type,
    target_id: it.id,
    target_title: it.title,
    target_owner: it.by,
    result,
    reason: reason || '',
    clauses: clauses || [],
    reviewer: (window.__reviewer || '主机'),
    created_at: now
  };
  const jobs = [];
  if(it.type==='hospital'){
    jobs.push({ table:'hospitals', op:'update', filters:[['id', it.id]], payload:{
      status: result==='passed' ? 'approved' : 'rejected',
      review_note: reason || '', reviewed_at: now } });
  }
  if(it.type==='fundraiser'){
    jobs.push({ table:'fundraisers', op:'update', filters:[['id', it.id]], payload:{
      status: result==='passed'
        ? ((Number(it.row.raised||0) >= Number(it.row.target||0)) ? 'closed' : 'active')
        : 'rejected',
      review_note: reason || '', reviewed_at: now } });
  }
  if(it.type==='treatment'){
    jobs.push({ table:'treatments', op:'update', filters:[['id', it.id]], payload:{
      audit_status: result==='passed' ? 'approved' : 'rejected',
      review_note: reason || '', reviewed_at: now } });
  }
  jobs.push({ table:'audit_logs', op:'insert', payload: log });
  try{
    for(const j of jobs) await apiQuery(j);
    toast(result==='passed' ? '已通过，结论已同步到服务器' : '已驳回，原因已记录');
  }catch(e){
    toast('保存失败：' + (e.message || e));
  }
  await render();
}

/* ============================================================
   六、图片放大
   ============================================================ */
let lbList = [], lbIdx = 0;
async function openLB(key, idx){
  const it = ITEMS.find(x=>x.key===key); if(!it) return;
  lbList = it.images; lbIdx = idx;
  await showLB();
}
async function showLB(){
  const im = lbList[lbIdx]; if(!im) return;
  const url = await mediaURL(im.path);
  document.getElementById('modalRoot').innerHTML = `
    <div class="lb" onclick="if(event.target===this)closeModal()">
      <button class="x" onclick="closeModal()">×</button>
      ${lbList.length>1?`<button class="nav prev" onclick="lbStep(-1)">‹</button>
      <button class="nav next" onclick="lbStep(1)">›</button>`:''}
      ${mediaKind(im.path)==='video'
        ? `<video src="${url||''}" controls style="max-width:88vw;max-height:84vh"></video>`
        : `<img src="${url||''}" alt="${esc(im.label)}">`}
      <div class="count">${esc(im.label)} · ${lbIdx+1}/${lbList.length}</div>
    </div>`;
}
function lbStep(d){
  lbIdx = (lbIdx + d + lbList.length) % lbList.length;
  showLB();
}

/* ============================================================
   七、启动
   ============================================================ */
function reload(){
  mediaCache.clear();
  render();
  toast('已重新读取本地数据');
}
let toastTimer = null;
function toast(msg){
  const t = document.getElementById('toast');
  t.textContent = msg; t.classList.add('on');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(()=>t.classList.remove('on'), 2200);
}
document.addEventListener('keydown', e=>{
  if(e.key==='Escape') closeModal();
});
/* 主程序在另一个标签页写入时，自动同步 */
window.addEventListener('storage', e=>{
  if(e.key === DB_KEY) render();
});
render();
/* 记录审核人（主机昵称），写进审核日志 */
(async ()=>{
  try{
    const r = await fetch('/api/auth/me', { headers:{ 'Authorization':'Bearer ' + TOKEN } });
    const j = await r.json();
    if(j && j.user) window.__reviewer = j.user.name;
  }catch(e){}
})();
</script>
</body>
</html>
"""

CSS = _html_or_inline("_t_css.txt", CSS)
BODY = _html_or_inline("_t_body.txt", BODY)
JS = _html_or_inline("_t_js9.txt", JS)

EXTRA_CSS = """
/* ---- 放大使用场景：桌面端容器更宽 ---- */
#phone{max-width:760px}
@media (min-width:900px){
  #phone{max-width:880px; box-shadow:0 0 0 1px rgba(0,0,0,.04), 0 24px 80px rgba(34,48,31,.16)}
}
header .hd-btn:active{transform:scale(.96)}

/* ---- 扫描页框选主体（移植自单机版） ---- */
.scan-box-wrap{position:relative; margin-top:10px; line-height:0; border-radius:12px; overflow:hidden; background:#eef1ea}
.scan-box-wrap .scan-preview{max-height:none; object-fit:fill; height:auto; display:block; border-radius:12px}
.scan-box-wrap canvas{position:absolute; left:0; top:0; width:100%; height:100%; touch-action:none; cursor:crosshair; border-radius:12px}
.scan-box-tools{display:flex; align-items:center; justify-content:space-between; gap:10px; margin-top:8px; flex-wrap:wrap}
.scan-box-tools .btn{flex:none}

/* ---- 增强抠图设置 ---- */
.en-switch{position:relative; display:inline-block; width:46px; height:26px; flex:0 0 auto; cursor:pointer; vertical-align:middle}
.en-switch input{position:absolute; opacity:0; width:0; height:0}
.en-switch .track{position:absolute; inset:0; background:#cdd4cc; border-radius:999px; transition:background .18s}
.en-switch .track:before{content:''; position:absolute; left:3px; top:3px; width:20px; height:20px; border-radius:50%; background:#fff; box-shadow:0 1px 3px rgba(0,0,0,.18); transition:transform .18s}
.en-switch input:checked + .track{background:var(--green)}
.en-switch input:checked + .track:before{transform:translateX(20px)}
.en-badge{display:inline-block; font-size:11px; font-weight:700; padding:2px 8px; border-radius:999px; background:#eef3ec; color:var(--green-d)}
.en-badge.off{background:#f0f1ee; color:var(--sub)}
.en-state{font-size:12px; line-height:1.7; color:var(--sub); margin-top:8px}
.en-state .ok{color:var(--green-d); font-weight:700}
.en-state .warn{color:var(--orange); font-weight:700}
.en-file{font-size:11px; color:var(--sub); word-break:break-all; margin-top:6px}
.en-note{font-size:11.5px; line-height:1.7; color:var(--sub); margin-top:10px}
.en-note b{color:var(--ink)}
.en-progress{height:6px; border-radius:999px; background:#eef1ea; overflow:hidden; margin-top:8px}
.en-progress i{display:block; height:100%; width:0; background:var(--green); transition:width .3s}

/* ---- 救助规范与权益中心 (PLAN) ---- */
/* ============================================================
   救助规范与权益中心 (PLAN) —— 依据《流浪猫积分与捐助体系执行方案》
   风格沿用项目简洁朴素画风，全部复用现有 CSS 变量
   ============================================================ */
.pl-hub{display:flex;align-items:center;gap:12px;padding:14px;border:1.5px solid var(--line,#e6e9e5);border-radius:16px;background:linear-gradient(135deg,#f3f8f2,#fbfcf9);cursor:pointer;margin-bottom:12px}
.pl-hub:active{transform:scale(.99)}
.pl-hub .ic{font-size:26px;flex:0 0 auto}
.pl-hub .tx{flex:1;min-width:0;display:flex;flex-direction:column;gap:2px}
.pl-hub .tx b{font-size:14px;color:var(--ink,#2b332e)}
.pl-hub .tx span{font-size:11.5px;color:var(--sub,#8b938d)}
.pl-hub .go{font-size:20px;color:var(--green-d,#476654)}
.pl-bar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;font-size:11.5px;color:var(--sub,#8b938d);padding:8px 2px 10px}
.pl-bar a{color:var(--green-d,#476654);font-weight:700;text-decoration:none}
.pl-sec{margin:14px 0 6px;font-size:13px;font-weight:700;color:var(--ink,#2b332e)}
.pl-note{font-size:11.5px;line-height:1.75;color:var(--sub,#8b938d);background:#f7f9f6;border-radius:12px;padding:10px 12px;margin:8px 0}
.pl-note b{color:var(--green-d,#476654)}
.pl-note.warn{background:#fbf5ec;color:#8a6a44}
.pl-note.warn b{color:#b07d55}
.pl-pts{display:flex;align-items:baseline;gap:8px;padding:12px 14px;border-radius:14px;background:#fff;border:1.5px solid var(--line,#e6e9e5);margin:6px 0}
.pl-pts .n{font-size:30px;font-weight:800;color:var(--green-d,#476654);line-height:1}
.pl-pts .u{font-size:12px;color:var(--sub,#8b938d)}
.pl-pts .tag{margin-left:auto;font-size:11px;font-weight:700;color:var(--green-d,#476654);background:#eef3ec;border-radius:999px;padding:3px 10px}
.pl-stat{display:flex;gap:8px;margin:8px 0}
.pl-stat div{flex:1;text-align:center;background:#fff;border:1.5px solid var(--line,#e6e9e5);border-radius:12px;padding:9px 4px}
.pl-stat b{display:block;font-size:18px;color:var(--ink,#2b332e)}
.pl-stat span{font-size:11px;color:var(--sub,#8b938d)}
.pl-v{display:flex;align-items:center;gap:10px;padding:11px 12px;border:1.5px solid var(--line,#e6e9e5);border-radius:14px;background:#fff;margin:8px 0}
.pl-v .em{font-size:22px;flex:0 0 auto}
.pl-v .info{flex:1;min-width:0}
.pl-v .info b{font-size:13px;color:var(--ink,#2b332e)}
.pl-v .info span{display:block;font-size:11px;color:var(--sub,#8b938d);margin-top:2px}
.pl-v .cost{font-size:12px;font-weight:700;color:var(--orange,#b07d55);white-space:nowrap}
.pl-ticket{border:1.5px dashed var(--green,#5b7f6b);border-radius:14px;padding:11px 12px;margin:8px 0;background:#f8fbf7}
.pl-ticket .t1{font-size:13px;font-weight:700;color:var(--ink,#2b332e)}
.pl-ticket .t2{font-size:11px;color:var(--sub,#8b938d);margin-top:3px;line-height:1.6}
.pl-ticket .code{font-size:11px;letter-spacing:1px;color:var(--green-d,#476654);margin-top:6px;font-weight:700}
.pl-arch{display:flex;align-items:center;gap:10px;padding:12px;border-radius:14px;background:#f7f9f6;margin:6px 0}
.pl-arch .em{font-size:30px}
.pl-arch .info b{font-size:15px;color:var(--ink,#2b332e)}
.pl-arch .info span{display:block;font-size:11.5px;color:var(--sub,#8b938d);margin-top:3px}
.pl-badge{display:inline-block;font-size:10.5px;font-weight:700;padding:2px 9px;border-radius:999px;background:#eef3ec;color:var(--green-d,#476654)}
.pl-badge.gray{background:#f0f1ee;color:var(--sub,#8b938d)}
.pl-badge.gold{background:#fbf3e2;color:#a68a4a}
.pl-badge.red{background:#f9ecec;color:#b25b5b}
.pl-kv{font-size:12px;color:var(--ink,#2b332e);line-height:1.9}
.pl-kv .k{color:var(--sub,#8b938d)}
.pl-mem{text-align:center;padding:14px 10px 6px}
.pl-mem .em{font-size:44px}
.pl-mem .nm{font-size:17px;font-weight:800;color:var(--ink,#2b332e);margin-top:4px}
.pl-mem .sub{font-size:11.5px;color:var(--sub,#8b938d);margin-top:4px}
.pl-fw{border-top:1px solid var(--line,#e6e9e5);padding:9px 0;font-size:12px;color:var(--ink,#2b332e)}
.pl-fw .by{font-size:11px;color:var(--sub,#8b938d)}
.pl-fw .rep{float:right;font-size:11px;color:var(--sub,#8b938d);cursor:pointer}
.pl-tag{text-align:center;padding:10px}
.pl-tag .plate{border:2px solid var(--green,#5b7f6b);border-radius:16px;padding:16px;background:#fbfdf9;max-width:280px;margin:0 auto}
.pl-tag .plate .em{font-size:34px}
.pl-tag .plate .code{font-size:18px;font-weight:800;letter-spacing:2px;color:var(--green-d,#476654);margin:6px 0}
.pl-tag .plate .nm{font-size:13px;color:var(--ink,#2b332e)}
.pl-tag .plate .sp{font-size:11px;color:var(--sub,#8b938d);margin-top:6px;word-break:break-all}
.pl-pub{border:1.5px solid var(--line,#e6e9e5);border-radius:12px;padding:10px 12px;margin:7px 0;background:#fff}
.pl-pub .r1{display:flex;justify-content:space-between;gap:8px;font-size:13px;font-weight:700;color:var(--ink,#2b332e)}
.pl-pub .r2{font-size:11.5px;color:var(--sub,#8b938d);margin-top:4px;line-height:1.6}
.pl-guide h4{font-size:13px;color:var(--green-d,#476654);margin:14px 0 4px}
.pl-guide p{font-size:12px;line-height:1.8;color:var(--ink,#2b332e);margin:0}
/* 不用 .x：主程序 .modal .x 是关闭按钮（float:right/font-size:20px），会串样式 */
.pl-neg{color:var(--red,#b25b5b);font-weight:700}
.pl-guide .o{color:var(--green-d,#476654);font-weight:700}

"""


CSS = CSS.rstrip() + "\n" + EXTRA_CSS


# 救助规范与权益中心模块（产品侧，纯前端，挂现有数据行扩展字段）
PLAN_JS = r"""
/* ============================================================
   救助规范与权益中心 (PLAN)
   依据《流浪猫积分与捐助体系执行方案》在产品侧落地：
   - 积分只送不卖，只能由行为奖励折算；兑换给「指定服务券」，不是余额
   - 名字随档案走，领养交的是命名权；纪念页是纪念物不是替代品、两级终态
   - 点位二维码铭牌（深链，不通电不联网）、打卡观测、点位百米级模糊、脱敏公示
   数据全部挂在现有 pokedex / profiles 行的 pl_* 扩展字段，不新增表、不改权限。
   ============================================================ */
(function(){
'use strict';

/* 主程序用顶层 const S 声明全局状态（const 不会挂到 window），而本模块多处
   用 window.S 做存在性守卫、再用裸 S 取值。若不把同一个对象引用挂上去，
   window.S 恒为 undefined → findDex 永远返回 null（纪念页/告别墙空壳）、
   uid() 在服务器版会错退回 'trial-trainer'（积分挂到错误身份下）。
   这一行是两版通用的运行时修正，不改数据结构、不动权限。 */
try{ if(!window.S && typeof S!=='undefined') window.S = S; }catch(e){}

/* 指定服务券目录：方案里积分换的是猫粮猫砂等实物 / 小额服务，不是账户余额 */
var CAT = [
  {title:'猫粮一份',       spec:'平台自营点 / 合作门店自提', cost:30, em:'🐟'},
  {title:'猫砂一份',       spec:'平台自营点 / 合作门店自提', cost:30, em:'🪣'},
  {title:'宠物用品小包',   spec:'平台自营点 / 合作门店自提', cost:40, em:'🧶'},
  {title:'小额服务券',     spec:'洗护 / 基础检查 · 指定门店核销', cost:60, em:'🩺'}
];
/* 积分只由行为奖励折算：收服一只 +8、发一条动态 +3、打卡观测一次 +5。绝无购买入口 */
var RULE = {dex:8, post:3, obs:5};
var BAN = '积分由平台赠予、只送不卖：只能靠收服 / 发动态 / 打卡观测这些行为获得，不能购买、不能充值、不能提现、不折现金、不能转让，也不是账户余额。兑换拿到的是「指定服务券」，不是钱。';

function uid(){ return (window.S && S.user && S.user.id) || 'trial-trainer'; }
function now(){ return new Date().toISOString(); }
function db(t){ return window.dbf(t); }
function E(s){ return window.esc ? esc(s) : String(s==null?'':s); }
function T(m){ if(window.toast) toast(m); }
function money2(n){ return window.money ? money(n) : ('¥'+n); }
/* 对外模糊：只留到 0.01°（约公里级），不让别人拿几个点反推观测者住址 */
function fuzzy(lat,lng){
  var a=parseFloat(lat), b=parseFloat(lng);
  if(!isFinite(a)||!isFinite(b)) return '未标记';
  return a.toFixed(2)+', '+b.toFixed(2);
}
/* 观测时间对外只到「日期」，不写具体几点 */
function dayOnly(){ var d=new Date(); return d.getFullYear()+'-'+String(d.getMonth()+1).padStart(2,'0')+'-'+String(d.getDate()).padStart(2,'0'); }
/* 脱敏：姓名只留首字 */
function maskName(s){ s=String(s||'匿名').trim(); return s.length<=1 ? s : s[0]+'**'; }

function modal(html){
  openModal(html);
  if(window.attachMedia){ try{ attachMedia(document.getElementById('modalRoot')); }catch(e){} }
}
function findDex(id){
  var d = (window.S && S.dex || []).find(function(x){ return String(x.id)===String(id); });
  return d || null;
}
function imgOf(d){
  var p = d && (d.card_path || d.cutout_path || d.photo_path);
  if(!p) return '';
  return '<img data-media="'+E(p)+'" style="width:100%;max-height:190px;object-fit:contain;border-radius:14px;background:#eef1ea">';
}

/* ---- profile 上的积分账本：不存在则补建一行，老数据缺字段用 0 兜底 ---- */
async function getProf(){
  var r = await db('profiles').select('*').eq('owner_id', uid()).limit(1);
  var p = (r.data && r.data[0]) || null;
  if(!p){
    var ins = await db('profiles').insert({pl_earned:0, pl_spent:0, pl_ledger:[], pl_vouchers:[]}).select();
    p = ins.data || {};
  }
  return {
    id:p.id, pl_earned:Number(p.pl_earned||0), pl_spent:Number(p.pl_spent||0),
    pl_ledger:p.pl_ledger||[], pl_vouchers:p.pl_vouchers||[], _raw:p
  };
}
async function setProf(patch){
  var p = await getProf();
  if(p.id) await db('profiles').update(patch).eq('id', p.id);
  if(window.S && S.profile && String(S.profile.id)===String(p.id)) Object.assign(S.profile, patch);
  return p;
}
/* 核心：按真实行为折算积分（只增不减的「累计获得」），差额补记台账。
   余额 = 累计获得 − 累计兑换消耗。没有任何地方能「买入」积分。 */
async function sync(){
  var p = await getProf();
  var dex = (await db('pokedex').select('*').eq('owner_id', uid())).data || [];
  var posts = (await db('posts').select('*').eq('owner_id', uid())).data || [];
  var obs = 0;
  dex.forEach(function(d){ obs += (d.pl_obs||[]).length; });
  var earned = dex.length*RULE.dex + posts.length*RULE.post + obs*RULE.obs;
  if(earned > p.pl_earned){
    var diff = earned - p.pl_earned;
    var led = p.pl_ledger.slice();
    led.unshift({t:now(), reason:'行为奖励', delta:diff, note:'收服 / 动态 / 打卡累计折算'});
    await setProf({pl_earned:earned, pl_ledger:led});
    p.pl_earned = earned; p.pl_ledger = led;
  }
  return p;
}

/* ================= 权益中心 hub ================= */
async function openHub(){
  var p = await sync();
  var bal = p.pl_earned - p.pl_spent;
  modal(
    '<h3>⚖️ 救助规范与权益中心</h3>'+
    '<div class="sub">积分与定向认捐是两码事：账分开、用途分开、谁都能查</div>'+
    '<div class="pl-pts"><span class="n">'+bal+'</span><span class="u">可用积分</span><span class="tag">只送不卖</span></div>'+
    '<div class="grid2" style="margin-top:10px">'+
      '<button class="btn sec sm" onclick="PLAN.openWallet()">🎟️ 积分 / 服务券</button>'+
      '<button class="btn sec sm" onclick="PLAN.openGuide()">📖 救助规范</button>'+
      '<button class="btn sec sm" onclick="PLAN.openPublic()">📊 救助公示</button>'+
      '<button class="btn sec sm" onclick="PLAN.openTag()">🏷️ 点位铭牌 / 打卡</button>'+
    '</div>'+
    '<div class="pl-note">两笔钱<b>各走各的账</b>：积分是平台白送的行为奖励，换的是猫粮猫砂这类实物和小额服务；'+
      '定向认捐是你指定用途、只付给宠物医院这类查得清的服务的钱，平台只代管、按核销单一笔一笔结算，<b>不预存</b>。'+
    '</div>'+
    '<div class="pl-note warn">范围外（试点期明确不做）：智能猫屋与云投喂、实时视频直播、全自动猫脸识别、'+
      '以猫的名义做拟真对话 / 语音。这些要么得一直投硬件钱，要么收益靠还没验证的用户规模，先搁着。</div>'
  );
}

/* ================= 积分钱包 / 指定服务券 ================= */
async function openWallet(){
  var p = await sync();
  var bal = p.pl_earned - p.pl_spent;
  var led = p.pl_ledger.slice(0,8), vs = p.pl_vouchers;
  var vh = CAT.map(function(c,i){
    return '<div class="pl-v"><span class="em">'+c.em+'</span>'+
      '<div class="info"><b>'+E(c.title)+'</b><span>'+E(c.spec)+' · 指定服务券，不是余额</span></div>'+
      '<span class="cost">'+c.cost+' 分</span>'+
      '<button class="btn sm" style="width:auto;margin:0;padding:6px 10px" onclick="PLAN.redeem('+i+')">兑换</button></div>';
  }).join('');
  var lh = led.length ? led.map(function(x){
    return '<div class="li"><div class="lbody"><div class="ltop"><b style="color:'+(x.delta>=0?'var(--green-d)':'var(--orange)')+'">'+(x.delta>=0?'+':'')+x.delta+'</b>'+
      '<span class="sub">'+E(x.reason)+'</span></div>'+
      '<div class="sub" style="font-size:11px">'+E(x.note||'')+'</div></div></div>';
  }).join('') : '<div class="sub">还没有积分记录，去打卡观测或收服几只就有啦</div>';
  var th = vs.length ? vs.map(function(v){
    return '<div class="pl-ticket"><div class="t1">🎟️ '+E(v.title)+(v.used?' <span class="pl-badge gray">已核销</span>':'')+'</div>'+
      '<div class="t2">'+E(v.spec)+' · 兑换扣 '+v.cost+' 分 · 不可转让、不折现金、不与现金搭付</div>'+
      '<div class="code">券号 '+E(v.id)+' · '+E((v.issued||'').slice(0,10))+'</div></div>';
  }).join('') : '<div class="sub">还没有兑换过服务券</div>';
  modal(
    '<h3>🎟️ 我的积分与服务券</h3>'+
    '<div class="pl-pts"><span class="n">'+bal+'</span><span class="u">可用积分</span><span class="tag">平台赠予</span></div>'+
    '<div class="pl-note">'+BAN+'</div>'+
    '<div class="pl-sec">兑换指定服务券</div>'+ vh +
    '<div class="pl-sec">已兑换的服务券</div>'+ th +
    '<div class="pl-sec">积分台账（最近 8 条）</div>'+ lh +
    '<div class="grid2" style="margin-top:12px">'+
      '<button class="btn sec sm" onclick="PLAN.openHub()">← 返回</button>'+
      '<button class="btn sec sm" onclick="PLAN.openGuide()">📖 看规范</button></div>'
  );
}
async function redeem(i){
  var c = CAT[i]; if(!c) return;
  var p = await sync();
  var bal = p.pl_earned - p.pl_spent;
  if(bal < c.cost) return T('积分还不够，多打卡观测几只吧');
  var v = {id:'Q'+Date.now().toString(36).toUpperCase(), title:c.title, spec:c.spec, cost:c.cost, issued:now(), used:false};
  var vs = p.pl_vouchers.slice(); vs.unshift(v);
  var led = p.pl_ledger.slice(); led.unshift({t:now(), reason:'兑换 '+c.title, delta:-c.cost, note:'发券登记备查 · 核销时确认支出'});
  await setProf({pl_spent:p.pl_spent + c.cost, pl_vouchers:vs, pl_ledger:led});
  T('已兑换指定服务券：'+c.title+' 🎟️');
  openWallet();
}

/* ================= 救助规范（把方案的产品主张讲清楚） ================= */
function openGuide(){
  modal(
    '<h3>📖 救助规范</h3>'+
    '<div class="sub">这套体系怎么运转，一次说明白</div>'+
    '<div class="pl-note"><b>01 · 两笔钱分开。</b>积分是平台白送的营销权益；定向认捐是你指定用途的钱。'+
      '账要分开、轨要分开、权限也要分开，绝不让两条线花同一笔钱。</div>'+
    '<div class="pl-note"><b>02 · 积分只送不卖。</b>不能买、不能充值、不能提现、不折现金、不能转让，也不是账户余额。'+
      '兑的时候给你的是「指定服务券」，不是钱，平台在核销那一刻才确认支出。</div>'+
    '<div class="pl-note"><b>03 · 认捐只付查得清的服务。</b>钱只花在宠物医院这类有病历、有票据、有影像、'+
      '事后能查的第三方服务上；不能拿去买会脱离救助场景流转的实物，那样既证明不了用在猫身上，也容易成套现路子。</div>'+
    '<div class="pl-note"><b>04 · 不预存、按单结算。</b>钱始终在平台或有资质的基金会账户里，按核销单一笔一笔付，'+
      '不让机构先存钱、不放备用金，机构哪天关门也不会牵连到你的钱。</div>'+
    '<div class="pl-note"><b>05 · 名字随档案走。</b>猫被领养后，档案编号和名字都留着，只把状态改成「已领养」。'+
      '移交的是<b>命名权</b>不是名字：起名权从社区转到收养家庭，社区不再一起改名、不再加别名。</div>'+
    '<div class="pl-note"><b>06 · 纪念页是纪念物，不是替代品。</b>只读，放照片、名字来历、在册天数、常待点位、观测记录，'+
      '加一堵告别墙；<b class="pl-neg">不放付费点</b>，也<b class="pl-neg">不以猫的名义生成对话 / 语音 / 行为</b>。'+
      '「长期没看到」和「确认离世」分两级，后者要提交说明并经人工确认，还留着撤回的口子 —— 把消失直接当成离世，是这里唯一会真正伤到人的错。</div>'+
    '<div class="pl-note"><b>07 · 点位用二维码铭牌，不建智能猫屋。</b>一块亚克力 / PVC 牌子，单块数元到十余元，'+
      '不用通电、不用联网，坏了随手补一块。扫一下就进这个点位常驻猫的图鉴，打个卡写一条观测，还攒积分。</div>'+
    '<div class="pl-note"><b>08 · 隐私守住。</b>观测点位对外只到公里级、不让人反推你住哪；观测记录对外只写日期不写谁、不写几点；'+
      '照片里带人脸 / 门牌的，上传前请先打码。</div>'+
    '<div class="pl-note warn"><b>范围外（暂不做）：</b>智能猫屋与云投喂、实时视频直播、全自动猫脸识别、拟真数字形象与语音交互。'+
      '识别只作候选召回、结果要人工确认；纪念页只做静态展示。</div>'+
    '<div class="grid2" style="margin-top:12px">'+
      '<button class="btn sec sm" onclick="PLAN.openHub()">← 返回</button>'+
      '<button class="btn sec sm" onclick="closeModal()">知道了</button></div>'
  );
}

/* ================= 救助公示（脱敏 + 点位模糊） ================= */
async function openPublic(){
  var fr = (await db('fundraisers').select('*').order('created_at',{ascending:false}).limit(30)).data || [];
  var tr = (await db('treatments').select('*').order('created_at',{ascending:false}).limit(30)).data || [];
  var dn = (await db('donations').select('*').order('created_at',{ascending:false}).limit(30)).data || [];
  var st = {pending_review:'待审核', active:'进行中', closed:'已达标', rejected:'未通过'};
  var fh = fr.length ? fr.map(function(f){
    return '<div class="pl-pub"><div class="r1"><span>'+E(f.title||'救助项目')+'</span>'+
      '<span style="color:var(--orange)">'+money2(f.raised||0)+' / '+money2(f.target||0)+'</span></div>'+
      '<div class="r2">机构：'+E(f.hospital_name||'—')+' · 状态：'+E(st[f.status]||f.status||'—')+
      ' · 公示已脱敏，点位按公里级模糊</div></div>';
  }).join('') : '<div class="sub">暂无救助项目</div>';
  var dh = dn.length ? dn.map(function(x){
    return '<div class="li"><div class="lbody"><div class="ltop"><b>'+money2(x.amount)+'</b>'+
      '<span class="sub">'+E(maskName(x.donor_name))+' · '+E((x.created_at||'').slice(0,10))+'</span></div></div></div>';
  }).join('') : '<div class="sub">暂无定向认捐记录</div>';
  modal(
    '<h3>📊 救助公示</h3>'+
    '<div class="sub">项目 / 机构 / 金额 / 凭证都摆出来，个人信息一律脱敏</div>'+
    '<div class="pl-note">认捐只付查得清的医疗服务，用途受限、按核销单逐笔结算、<b>不预存</b>。'+
      '这里展示的姓名只留首字，点位只到公里级，观测者 / 精确时间不下发。</div>'+
    '<div class="pl-sec">救助项目（'+fr.length+'）</div>'+ fh +
    '<div class="pl-sec">认捐记录（'+dn.length+'，已脱敏）</div>'+ dh +
    '<div class="pl-sec">救治凭证（'+tr.length+'）</div>'+
      (tr.length? '<div class="pl-note">共 '+tr.length+' 条救治记录，凭证影像按核销单归档，仅展示必要信息。</div>'
                : '<div class="sub">暂无救治凭证</div>')+
    '<div class="grid2" style="margin-top:12px">'+
      '<button class="btn sec sm" onclick="PLAN.openHub()">← 返回</button>'+
      '<button class="btn sec sm" onclick="closeModal()">关闭</button></div>'
  );
}

/* ================= 点位二维码铭牌 + 打卡观测 ================= */
function pointLink(d){
  var code = 'P'+String(d.id||0).padStart(4,'0');
  var base = location.href.split('?')[0].split('#')[0];
  return {code:code, url:base+'?point='+encodeURIComponent(code)};
}
async function openTag(){
  var dex = (window.S && S.dex && S.dex.length) ? S.dex
          : ((await db('pokedex').select('*').eq('owner_id',uid()).order('created_at',{ascending:false})).data||[]);
  var intro = '<div class="pl-note">用一块亚克力 / PVC <b>二维码铭牌</b>替代智能猫屋：挂在点位、小区出入口、沿街店铺，'+
    '单块数元到十余元，<b>不用通电、不用联网</b>，坏了随手补一块。把下面的链接生成二维码印上去，'+
    '一扫就进这只猫的图鉴，打个卡写一条观测记录，顺带攒积分。</div>';
  var body = dex.length ? dex.map(function(d){
    var pl = pointLink(d);
    var cnt = (d.pl_obs||[]).length;
    return '<div class="pl-tag"><div class="plate">'+
      '<div class="em">🐾</div><div class="code">'+E(pl.code)+'</div>'+
      '<div class="nm">'+E(d.name||'未命名')+' · 常驻点位</div>'+
      '<div class="sp">📍 '+E(fuzzy(d.lat,d.lng))+'（已模糊） · 观测 '+cnt+' 次</div>'+
      '</div>'+
      '<div class="grid2" style="margin-top:8px">'+
        '<button class="btn sec sm" onclick="PLAN.copyTag('+d.id+')">🔗 复制铭牌链接</button>'+
        '<button class="btn sm" onclick="PLAN.checkin('+d.id+')">📍 扫码打卡 +'+RULE.obs+'</button>'+
      '</div></div>';
  }).join('') : '<div class="sub">还没有常驻猫，先去收服几只吧</div>';
  modal('<h3>🏷️ 点位铭牌 / 观测打卡</h3>'+ intro + body +
    '<div class="grid2" style="margin-top:12px">'+
      '<button class="btn sec sm" onclick="PLAN.openHub()">← 返回</button>'+
      '<button class="btn sec sm" onclick="closeModal()">关闭</button></div>');
}
function copyTag(id){
  var d = findDex(id); if(!d) return;
  var u = pointLink(d).url;
  if(navigator.clipboard && navigator.clipboard.writeText){
    navigator.clipboard.writeText(u).then(function(){ T('铭牌链接已复制，去生成二维码印牌吧 🔗'); },
      function(){ T('链接：'+u); });
  } else T('链接：'+u);
}
async function checkin(id){
  var d = findDex(id);
  if(!d){ var r=await db('pokedex').select('*').eq('id',id).limit(1); d=(r.data&&r.data[0])||null; }
  if(!d) return T('没找到这只猫的档案');
  var obs = (d.pl_obs||[]).slice();
  obs.unshift({d:dayOnly(), spot:fuzzy(d.lat,d.lng), by:'社区观测者'});
  await db('pokedex').update({pl_obs:obs, pl_lastseen:now()}).eq('id', id);
  if(window.S && S.dex){ var x=S.dex.find(function(y){return String(y.id)===String(id);}); if(x){ x.pl_obs=obs; x.pl_lastseen=now(); } }
  await sync();
  T('打卡成功，观测 +1，行为积分 +'+RULE.obs+' 📍');
  openTag();
}

/* ================= 档案生命周期（图鉴详情入口） ================= */
function statusBadge(d){
  var s = d.pl_status || 'active';
  var m = {active:['在册','pl-badge'], adopted:['已领养','pl-badge gold'],
           long_absent:['长期未观测','pl-badge gray'], deceased:['确认离世','pl-badge red']};
  var x = m[s] || m.active;
  return '<span class="'+x[1]+'">'+x[0]+'</span>';
}
function daysInBook(d){
  var t = Date.parse(d.created_at||now());
  return Math.max(0, Math.floor((Date.now()-t)/86400000));
}
async function openArchive(id){
  var d = findDex(id);
  if(!d){ var r=await db('pokedex').select('*').eq('id',id).limit(1); d=(r.data&&r.data[0])||null; }
  if(!d) return T('没找到这只猫的档案');
  var s = d.pl_status || 'active';
  var owner = d.pl_name_owner || 'community';
  var former = d.pl_former || [];
  var obs = d.pl_obs || [];
  var isFamily = owner==='family';
  var isGone = s==='deceased';
  var isAbsent = s==='long_absent';

  var head = '<div class="pl-arch"><span class="em">🐾</span><div class="info">'+
      '<b>'+E(d.name||'未命名')+'</b> '+statusBadge(d)+
      '<span>档案号 '+E('PK-'+String(d.id).padStart(4,'0'))+' · 在册 '+daysInBook(d)+' 天 · 命名权：'+(isFamily?'收养家庭':'社区共治')+'</span>'+
    '</div></div>'+
    '<div style="margin:8px 0">'+ (imgOf(d) || '<div class="sub">（还没有照片）</div>') +'</div>'+
    '<div class="pl-kv">'+
      '<div><span class="k">名字来历：</span>'+E(d.pl_origin||'还没写，去补一句吧')+'</div>'+
      '<div><span class="k">曾用名：</span>'+ (former.length?E(former.join('、')):'无') +
        (former.length&&isFamily?' <span class="k">（仅收养家庭可见，不对外展示）</span>':'') +'</div>'+
      '<div><span class="k">常待点位：</span>'+E(fuzzy(d.lat,d.lng))+' <span class="k">（已模糊到公里级）</span></div>'+
      '<div><span class="k">观测记录：</span>'+obs.length+' 次 · 最近 '+E((d.pl_lastseen||d.created_at||'').slice(0,10)||'—')+'</div>'+
      '<div><span class="k">公开范围：</span>'+ (d.pl_private?'仅收养家庭可见（公开页显示「已领养」）':'公开') +'</div>'+
    '</div>';

  var acts = '';
  if(isGone){
    acts = '<div class="pl-note warn">这份档案已转为<b>只读纪念</b>。它是个纪念物，不是替代品 —— '+
      '这里不会以它的名义生成对话、语音或新行为，也不放任何付费点。</div>'+
      '<div class="grid2" style="margin-top:10px">'+
        '<button class="btn sm" onclick="PLAN.openMemorial('+id+')">🕯️ 进入纪念页</button>'+
        '<button class="btn sec sm" onclick="PLAN.revoke('+id+')">↩️ 撤回（恢复在册）</button></div>';
  } else {
    var main = '';
    if(!isFamily){
      main += '<div class="pl-sec">领养 / 命名权移交</div>'+
        '<div class="pl-note">交出去的是<b>命名权</b>，不是名字。移交后起名权归收养家庭，社区停止共治、不再改名或加别名。</div>'+
        '<div class="grid3" style="margin-top:8px">'+
          '<button class="btn sec sm" onclick="PLAN.handover('+id+',\'keep\')">沿用原名</button>'+
          '<button class="btn sec sm" onclick="PLAN.handover('+id+',\'rename\')">家庭改名</button>'+
          '<button class="btn sec sm" onclick="PLAN.handover('+id+',\'private\')">不愿公开</button>'+
        '</div>';
    } else {
      main += '<div class="pl-sec">收养家庭</div>'+
        '<div class="pl-note">命名权已交给收养家庭。'+
          (s==='adopted'?'若猫重新回到街头，可用下方「家养转流浪」把档案退回在册。':'')+'</div>'+
        '<div class="grid2" style="margin-top:8px">'+
          '<button class="btn sec sm" onclick="PLAN.setFwOpen('+id+')">'+(d.pl_fw_open?'✅ 已开放老观测者留言':'允许老观测者留言')+'</button>'+
          '<button class="btn sec sm" onclick="PLAN.reverse('+id+')">↩️ 家养转流浪</button></div>';
    }
    var term = '<div class="pl-sec">档案终态（分两级）</div>'+
      '<div class="pl-note">'+(isAbsent
        ? '系统已按时间标为<b>长期未观测</b>：猫可能只是换了活动片区，档案仍能加观测、随时回到在册。'
        : '「长期未观测」由系统按时间自动标，可恢复、能继续加观测；「确认离世」要提交说明并经人工确认，之后转只读，还留着撤回通道。把消失直接当成离世，是这里唯一会真正伤到人的错。')+'</div>'+
      '<div class="grid2" style="margin-top:8px">'+
        (isAbsent
          ? '<button class="btn sec sm" onclick="PLAN.resume('+id+')">↩️ 恢复在册</button>'
          : '<button class="btn sec sm" onclick="PLAN.markTerminal('+id+',\'long_absent\')">长期未观测</button>')+
        '<button class="btn danger sm" onclick="PLAN.markTerminal('+id+',\'deceased\')">确认离世…</button>'+
      '</div>';
    var origin = '<div class="pl-sec">档案资料</div>'+
      '<div class="grid2" style="margin-top:6px">'+
        '<button class="btn sec sm" onclick="PLAN.setOrigin('+id+')">✍️ 写名字来历</button>'+
        '<button class="btn sec sm" onclick="PLAN.checkin('+id+')">📍 打卡观测</button></div>';
    acts = main + term + origin;
  }
  modal('<h3>📜 精灵档案</h3><div class="sub">名字随档案走，状态能变、身份不变</div>'+
    head + acts +
    '<div class="grid2" style="margin-top:14px">'+
      '<button class="btn sec sm" onclick="closeModal()">关闭</button>'+
      '<button class="btn sec sm" onclick="PLAN.openGuide()">📖 看规范</button></div>');
}
async function patchDex(id, patch){
  await db('pokedex').update(patch).eq('id', id);
  if(window.S && S.dex){ var x=S.dex.find(function(y){return String(y.id)===String(id);}); if(x) Object.assign(x, patch); }
}
async function setOrigin(id){
  var d=findDex(id)||{};
  var v = prompt('这个名字是怎么来的？（会留在档案里）', d.pl_origin||'');
  if(v==null) return;
  await patchDex(id, {pl_origin:String(v).slice(0,60)});
  T('名字来历已记下 ✍️'); openArchive(id);
}
async function handover(id, mode){
  var d=findDex(id)||{};
  if(mode==='keep'){
    await patchDex(id, {pl_status:'adopted', pl_name_owner:'family'});
    T('命名权已移交收养家庭，沿用原名 🏡'); openArchive(id); return;
  }
  if(mode==='private'){
    await patchDex(id, {pl_status:'adopted', pl_name_owner:'family', pl_private:true});
    T('档案转为私有，公开页显示「已领养」'); openArchive(id); return;
  }
  if(mode==='rename'){
    var nn = prompt('收养家庭想叫它什么？（原名会降为「曾用名」，社区检索仍能命中）', d.name||'');
    if(nn==null || !String(nn).trim()) return;
    var former = (d.pl_former||[]).slice();
    if(d.name && former.indexOf(d.name)<0) former.unshift(d.name);
    await patchDex(id, {name:String(nn).trim().slice(0,20), pl_former:former, pl_status:'adopted', pl_name_owner:'family'});
    T('已改用家庭新名，原名留作曾用名 🏡'); openArchive(id); return;
  }
}
async function setFwOpen(id){
  var d=findDex(id)||{};
  await patchDex(id, {pl_fw_open:!d.pl_fw_open});
  T(d.pl_fw_open?'已关闭老观测者留言':'已开放老观测者留言'); openArchive(id);
}
async function reverse(id){
  var d=findDex(id)||{};
  var former=(d.pl_former||[]).slice();
  if(d.name && former.indexOf(d.name)<0) former.unshift(d.name);
  await patchDex(id, {pl_status:'active', pl_name_owner:'community', pl_private:false, pl_former:former, pl_fw_open:false});
  T('已退回在册，家养名进别名池，由社区重新起名 🐾'); openArchive(id);
}
async function markTerminal(id, kind){
  if(kind==='long_absent'){
    await patchDex(id, {pl_status:'long_absent'});
    T('已标为「长期未观测」，随时可恢复、还能加观测'); openArchive(id); return;
  }
  /* 确认离世：提交说明 + 人工确认，之后只读、保留撤回 */
  var note = prompt('请写明确认依据（病历 / 现场说明等，会留在档案里）：','');
  if(note==null || !String(note).trim()) return;
  if(!confirm('这一步会把档案转为「只读纪念」。\n把「消失」直接当成「离世」是这个功能里唯一会真正伤到人的错。\n确认材料已核实、且收养家庭已知情？')) return;
  await patchDex(id, {pl_status:'deceased', pl_memorial_note:String(note).trim().slice(0,200), pl_memorial_at:now()});
  T('档案已转只读纪念 🕯️'); openMemorial(id);
}
async function resume(id){
  await patchDex(id, {pl_status:'active'});
  T('已恢复在册 🐾'); openArchive(id);
}
async function revoke(id){
  if(!confirm('撤回「确认离世」、把档案恢复为在册？')) return;
  await patchDex(id, {pl_status:'active', pl_memorial_note:'', pl_memorial_at:''});
  T('已撤回，档案恢复在册 ↩️'); openArchive(id);
}

/* ================= 只读纪念页 + 告别墙 ================= */
async function openMemorial(id){
  var d=findDex(id)||{};
  var fw=d.pl_fw||[];
  var canLeave = d.pl_status==='deceased' && (d.pl_name_owner!=='family' || d.pl_fw_open);
  var fwHtml = fw.length ? fw.map(function(x,i){
    return '<div class="pl-fw">'+E(x.text)+
      (x.reported?' <span class="pl-badge red">已举报</span>':'')+
      '<span class="by"> · '+E(x.by)+' · '+E(x.d)+'</span>'+
      '<span class="rep" onclick="PLAN.reportFw('+id+','+i+')">举报</span></div>';
  }).join('') : '<div class="sub">还没有人留言</div>';
  var leave = canLeave
    ? '<div class="grid2" style="margin-top:10px">'+
        '<input id="plFw" maxlength="50" placeholder="留一句话（最多 50 字）" style="width:100%;padding:9px;border:1.5px solid var(--line);border-radius:10px;font-size:13px">'+
        '<button class="btn sm" onclick="PLAN.farewell('+id+')">写下告别</button></div>'
    : '<div class="pl-note">这只猫已被领养，纪念页是否公开、老观测者能否留言，都先问过收养家庭 —— 社区的感情不越过监护权。</div>';
  modal(
    '<h3>🕯️ 纪念 · '+E(d.name||'')+'</h3>'+
    '<div class="pl-mem"><div class="em">🐾</div>'+
      '<div class="nm">'+E(d.name||'')+'</div>'+
      '<div class="sub">'+E('PK-'+String(d.id||0).padStart(4,'0'))+' · 在册 '+daysInBook(d)+' 天</div></div>'+
    '<div style="margin:8px 0">'+ (imgOf(d)||'') +'</div>'+
    '<div class="pl-kv">'+
      '<div><span class="k">名字来历：</span>'+E(d.pl_origin||'—')+'</div>'+
      '<div><span class="k">常待点位：</span>'+E(fuzzy(d.lat,d.lng))+'（已模糊）</div>'+
      '<div><span class="k">观测记录：</span>'+(d.pl_obs||[]).length+' 次</div>'+
      (d.pl_memorial_note?'<div><span class="k">确认说明：</span>'+E(d.pl_memorial_note)+'</div>':'')+
    '</div>'+
    '<div class="pl-note warn">这里只作<b>静态纪念</b>：只读，不放任何付费点，'+
      '也不会以它的名义生成对话、语音或新的行为。它来过这件事，摆出来就够了。</div>'+
    '<div class="pl-sec">告别墙</div>'+ fwHtml + leave +
    '<div class="grid2" style="margin-top:14px">'+
      '<button class="btn sec sm" onclick="PLAN.openArchive('+id+')">← 档案</button>'+
      '<button class="btn sec sm" onclick="PLAN.revoke('+id+')">↩️ 撤回纪念</button></div>'
  );
}
async function farewell(id){
  var el=document.getElementById('plFw'); if(!el) return;
  var t=String(el.value||'').trim().slice(0,50);
  if(!t) return T('写一句话再提交吧');
  var d=findDex(id)||{};
  var fw=(d.pl_fw||[]).slice(); fw.unshift({text:t, by:maskName(window.S&&S.user&&S.user.name||'社区成员'), d:dayOnly(), reported:false});
  await patchDex(id, {pl_fw:fw});
  T('已写下告别 🕯️'); openMemorial(id);
}
async function reportFw(id,i){
  var d=findDex(id)||{}; var fw=(d.pl_fw||[]).slice();
  if(!fw[i]) return; fw[i].reported=true;
  await patchDex(id, {pl_fw:fw});
  T('已举报，等守护者看看'); openMemorial(id);
}

/* 扫码进点位：URL 带 ?point=Pxxxx → 打开对应猫档案 */
function bootPoint(){
  try{
    var m=/[?&]point=([^&]+)/.exec(location.search||location.href);
    if(!m) return;
    var code=decodeURIComponent(m[1]);
    var num=parseInt(String(code).replace(/^\D+/,''),10);
    if(!isFinite(num)) return;
    var wait=setInterval(function(){
      if(window.S && S.user && S.dex){
        clearInterval(wait);
        if(findDex(num)){ setTimeout(function(){ openArchive(num); }, 400); }
      }
    },300);
    setTimeout(function(){ clearInterval(wait); }, 12000);
  }catch(e){}
}

window.PLAN = {
  openHub:openHub, openWallet:openWallet, redeem:redeem, openGuide:openGuide,
  openPublic:openPublic, openTag:openTag, copyTag:copyTag, checkin:checkin,
  openArchive:openArchive, setOrigin:setOrigin, handover:handover, setFwOpen:setFwOpen,
  reverse:reverse, markTerminal:markTerminal, resume:resume, revoke:revoke,
  openMemorial:openMemorial, farewell:farewell, reportFw:reportFw,
  /* 给验收脚本用的自检钩子 */
  _cat:CAT, _rule:RULE, _sync:sync, _fuzzy:fuzzy, _pointLink:pointLink
};
if(document.readyState==='loading') document.addEventListener('DOMContentLoaded', bootPoint);
else bootPoint();
})();

"""

def build_index():
    return "".join([
        "<!DOCTYPE html>\n<html lang=\"zh-CN\">\n<head>\n",
        "<meta charset=\"utf-8\">\n",
        "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, viewport-fit=cover\">\n",
        "<title>", APP_TITLE, "</title>\n",
        "<script>\n  window._TMapSecurityConfig = { serviceHost: '' };\n</script>\n",
        "<script src=\"https://map.qq.com/api/gljs?v=1.exp\"></script>\n",
        "<style>\n", CSS, "\n</style>\n</head>\n<body>\n",
        BODY, "\n<script>\n", SEED_JS, "\n", JS, "\n", PLAN_JS, "\n</script>\n</body>\n</html>\n",
    ])


# ============================================================ HTTP 服务


class Handler(BaseHTTPRequestHandler):
    server_version = "PokemonPals/1.0"
    protocol_version = "HTTP/1.1"

    # ---------- 工具 ----------
    def log_message(self, fmt, *args):
        if os.environ.get("QUIET") != "1":
            sys.stderr.write("%s - %s\n" % (self.address_string(), fmt % args))

    def _send(self, code, body, ctype="application/json; charset=utf-8", extra=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        if extra:
            for k, v in extra.items():
                self.send_header(k, v)
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False))

    def _err(self, msg, code=400):
        self._json({"error": str(msg)}, code)

    # ---------- 身份 ----------
    def _token(self):
        h = self.headers.get("Authorization") or ""
        if h.lower().startswith("bearer "):
            return h[7:].strip()
        return (self.headers.get("X-Token") or "").strip()

    def _require_user(self, role=None):
        u = auth_login_token(self._token())
        if not u:
            self._json({"error": "未登录或登录已失效", "need_login": True}, 401)
            return None
        if role == "host" and u.get("role") != "host":
            self._json({"error": "只有主机可以执行此操作", "forbidden": True}, 403)
            return None
        return u

    def _body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n <= 0:
            return b""
        if n > MAX_BODY:
            raise ValueError("请求体过大（上限 %d MB）" % (MAX_BODY // 1024 // 1024))
        return self.rfile.read(n)

    # ---------- 路由 ----------
    def do_GET(self):
        path = urlparse(self.path).path
        if path in ("/", "/index.html"):
            if not JS or not CSS:
                return self._err("缺少 _t_css.txt / _t_body.txt / _t_js5.txt，"
                                 "请把它们与 宝可梦.py 放在同一目录", 500)
            return self._send(200, build_index(), "text/html; charset=utf-8")
        if path in ("/admin", "/admin.html"):
            if not ADMIN_HTML:
                return self._send(404, "<h3>未找到 admin.html</h3>", "text/html; charset=utf-8")
            # 审核台仅主机可进：用 ?t=令牌 或 Authorization 头
            tok = (parse_qs(urlparse(self.path).query).get("t") or [""])[0] or self._token()
            u = auth_login_token(tok)
            if not u or u.get("role") != "host":
                return self._send(403, _forbidden_page(), "text/html; charset=utf-8")
            return self._send(200, ADMIN_HTML, "text/html; charset=utf-8")
        if path == "/qr":
            with DB_LOCK:
                db = load_db()
                inv = _active_invite(db)
            ip = local_ip()
            port = self.server.server_address[1]
            url = ("http://%s:%d/" % (ip, port)) if ip else ("http://127.0.0.1:%d/" % port)
            code = (inv or {}).get("code") or ""
            if code:
                url += "?invite=" + code
            return self._send(200, qr_page_html(url, code, ip, port), "text/html; charset=utf-8")
        if path == "/api/auth/status":
            return self._json(auth_status(self._token()))
        if path == "/api/auth/me":
            u = self._require_user()
            if not u:
                return
            return self._json({"user": u})
        if path == "/api/host/overview":
            u = self._require_user("host")
            if not u:
                return
            return self._json(host_overview(u, self.server.server_address[1]))
        if path == "/api/stats":
            with DB_LOCK:
                db = load_db()
            return self._json({t: len(db["rows"].get(t) or []) for t in TABLES})
        if path == "/api/models":
            return self._json(models_payload())
        if path == "/api/amap_key":
            return self._json({"key": load_settings().get("amap_key")})
        if path.startswith("/uploads/"):
            return self._serve_file(path[len("/uploads/"):])
        if path.startswith("/engine/"):
            return self._serve_engine(path[len("/engine/"):])
        if path == "/favicon.ico":
            return self._send(204, b"", "image/x-icon")
        return self._err("Not Found: " + path, 404)

    def _serve_engine(self, rel):
        """增强抠图用的端上模型 / 运行时（只读，仅允许 engine/ 下的文件）"""
        rel = posixpath.normpath("/" + rel).lstrip("/")
        full = os.path.abspath(os.path.join(ENGINE_DIR, rel))
        if not full.startswith(os.path.abspath(ENGINE_DIR) + os.sep) or not os.path.isfile(full):
            return self._err("Not Found", 404)
        low = full.lower()
        if low.endswith(".mjs") or low.endswith(".js"):
            ctype = "text/javascript; charset=utf-8"
        elif low.endswith(".wasm"):
            ctype = "application/wasm"
        elif low.endswith(".onnx"):
            ctype = "application/octet-stream"
        else:
            ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
        with open(full, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "public, max-age=86400")
        self.end_headers()
        try:
            self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _serve_file(self, rel):
        rel = posixpath.normpath("/" + rel).lstrip("/")
        full = os.path.abspath(os.path.join(UPLOAD_DIR, rel))
        if not full.startswith(os.path.abspath(UPLOAD_DIR) + os.sep) or not os.path.isfile(full):
            return self._err("Not Found", 404)
        ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
        with open(full, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "public, max-age=86400")
        self.end_headers()
        try:
            self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def do_POST(self):
        path = urlparse(self.path).path
        try:
            if path == "/api/auth/setup":
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(auth_setup(j.get("name"), j.get("pin")))
            if path == "/api/auth/register":
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(auth_register(j.get("name"), j.get("pin"),
                                                j.get("code") or j.get("invite"),
                                                j.get("avatar")))
            if path == "/api/auth/login":
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(auth_login(j.get("name"), j.get("pin")))
            if path == "/api/auth/logout":
                auth_logout(self._token())
                return self._json({"ok": True})
            if path == "/api/auth/profile":
                u = self._require_user()
                if not u:
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json({"user": auth_update_profile(
                    u["id"], j.get("name"), j.get("avatar"), j.get("bio"),
                    j.get("cover"))})
            if path == "/api/host/invite":
                u = self._require_user("host")
                if not u:
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(host_invite_action(u, j.get("action"), j.get("max_uses")))
            if path == "/api/host/user":
                u = self._require_user("host")
                if not u:
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(host_user_action(u, j.get("id"), j.get("action"), j.get("pin")))
            if path == "/api/friends":
                u = self._require_user()
                if not u:
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                try:
                    return self._json(friends_action(
                        u, j.get("action"), j.get("payload") or j,
                        self.server.server_address[1]))
                except PermissionError as e:
                    return self._err(e, 403)
                except ValueError as e:
                    return self._err(e, 400)
            if path == "/api/query":
                u = self._require_user()
                if not u:
                    return
                q = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(run_query(q, u))
            if path == "/api/upload":
                if not self._require_user():
                    return
                return self._json(self._handle_upload())
            if path == "/api/vision":
                if not self._require_user():
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(ai_recognize(j.get("image") or ""))
            if path == "/api/reset":
                u = self._require_user("host")
                if not u:
                    return
                with DB_LOCK:
                    db = load_db()
                    keep_users = db["rows"].get("users") or []
                    keep_codes = db["rows"].get("invite_codes") or []
                    keep_sessions = db["rows"].get("sessions") or []
                    keep_friends = db["rows"].get("friendships") or []
                    db = _blank()
                    db["rows"]["users"] = keep_users
                    db["rows"]["invite_codes"] = keep_codes
                    db["rows"]["sessions"] = keep_sessions
                    # 清空业务数据但保留好友关系（好友是账号之间的关系，不是业务数据）
                    db["rows"]["friendships"] = keep_friends
                    db["seq"]["friendships"] = len(keep_friends)
                    seed_demo(db)
                    seed_feed(db)
                    for t in BIZ_TABLES:
                        for r in db["rows"].get(t) or []:
                            if str(r.get("owner_id")) in ("trial-trainer", "guest", "None"):
                                r["owner_id"] = u["id"]
                    save_db(db)
                return self._json({"ok": True})
            if path == "/api/amap_key":
                u = self._require_user("host")
                if not u:
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                k = (j.get("key") or "").strip()
                s = load_settings()
                s["amap_key"] = k
                save_settings(s)
                return self._json({"ok": True, "key": k})
            if path == "/api/amap_search":
                if not self._require_user():
                    return
                j = json.loads(self._body().decode("utf-8") or "{}")
                return self._json(amap_search(j.get("name") or "", j.get("address") or ""))
            return self._err("Not Found: " + path, 404)
        except PermissionError as e:
            return self._json({"error": str(e), "forbidden": True}, 403)
        except ValueError as e:
            return self._json({"error": str(e)}, 400)
        except Exception as e:
            return self._err(e, 500)

    def _handle_upload(self):
        ctype = self.headers.get("Content-Type") or ""
        m = re.search(r'boundary=(?:"([^"]+)"|([^;]+))', ctype)
        if "multipart/form-data" not in ctype or not m:
            raise ValueError("请用 multipart/form-data 上传")
        boundary = (m.group(1) or m.group(2)).strip().encode()
        raw = self._body()
        parts = raw.split(b"--" + boundary)
        file_bytes, filename, folder = None, "file", "misc"
        for part in parts:
            if b"\r\n\r\n" not in part:
                continue
            head, content = part.split(b"\r\n\r\n", 1)
            content = content.rstrip(b"\r\n")
            if content.endswith(b"--"):
                content = content[:-2]
            head_txt = head.decode("utf-8", "replace")
            nm = re.search(r'name="([^"]*)"', head_txt)
            if not nm:
                continue
            name = nm.group(1)
            if name == "folder":
                folder = content.decode("utf-8", "replace").strip() or "misc"
            elif name == "file":
                file_bytes = content
                fn = re.search(r'filename="([^"]*)"', head_txt)
                if fn and fn.group(1):
                    filename = fn.group(1)
        if not file_bytes:
            raise ValueError("没有收到文件")
        folder = re.sub(r"[^a-zA-Z0-9_-]", "", folder) or "misc"
        ext = (os.path.splitext(filename)[1] or ".jpg").lower()
        ext = re.sub(r"[^a-z0-9.]", "", ext)[:8] or ".jpg"
        d = os.path.join(UPLOAD_DIR, folder)
        os.makedirs(d, exist_ok=True)
        fn = "%d-%s%s" % (int(time.time() * 1000), uuid.uuid4().hex[:6], ext)
        with open(os.path.join(d, fn), "wb") as f:
            f.write(file_bytes)
        return {"path": "/uploads/%s/%s" % (folder, fn), "size": len(file_bytes)}


# ============================================================ 启动


def local_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return None


# ============================================================ 二维码（手机扫码访问）


def make_qr_png(url):
    """生成二维码 PNG 字节，失败返回 None"""
    try:
        import base64
        import io

        import qrcode
        img = qrcode.make(url, border=2,
                          error_correction=qrcode.constants.ERROR_CORRECT_L)
        buf = io.BytesIO()
        img.save(buf, format="PNG")
        return base64.b64encode(buf.getvalue()).decode("ascii")
    except Exception:
        return None


def qr_page_html(url, code="", ip=None, port=None):
    b64 = make_qr_png(url)
    if b64:
        qr_img = ('<img src="data:image/png;base64,%s" '
                  'style="width:min(72vw,320px);image-rendering:pixelated">' % b64)
        hint = "手机扫码 → 自动带上分享码 → 填昵称和 PIN 即可加入"
    else:
        qr_img = ""
        hint = "本机缺少 qrcode 组件，请手动在手机浏览器输入下方网址"
    code_box = ""
    if code:
        code_box = ("<div style='margin-top:16px;background:#eef7f0;border:1px dashed #9ec7a8;"
                    "border-radius:14px;padding:12px'>"
                    "<div style='color:#5d7a63;font-size:12px;letter-spacing:1px'>分享码</div>"
                    "<div style='font-size:30px;font-weight:900;letter-spacing:4px;"
                    "color:#22301f;margin-top:2px'>%s</div></div>" % code)
    return ("<!doctype html><html lang='zh'><head><meta charset='utf-8'>"
            "<meta name='viewport' content='width=device-width, initial-scale=1'>"
            "<title>扫码加入 · %s</title></head>"
            "<body style='margin:0;min-height:100vh;display:flex;align-items:center;"
            "justify-content:center;background:#f6f7f2;font-family:system-ui'>"
            "<div style='background:#fff;border-radius:18px;padding:28px 26px;"
            "box-shadow:0 10px 30px rgba(34,48,31,.14);text-align:center;max-width:88vw'>"
            "<div style='font-size:19px;font-weight:800;margin-bottom:6px'>"
            "🐾 现实版宝可梦 · 扫码加入</div>"
            "<div style='color:#777;font-size:13px;margin-bottom:14px'>%s</div>"
            "%s%s<div style='margin-top:14px;font-weight:700;word-break:break-all;"
            "font-size:13px;color:#445143'>%s</div>"
            "<div style='color:#999;font-size:12px;margin-top:10px'>"
            "需手机与电脑连接同一 WiFi；若打不开，请允许 Python 通过 Windows 防火墙</div>"
            "</div></body></html>"
            % (APP_TITLE, hint, qr_img, code_box, url))


def _forbidden_page():
    return ("<!doctype html><html lang='zh'><head><meta charset='utf-8'>"
            "<meta name='viewport' content='width=device-width, initial-scale=1'>"
            "<title>仅主机可访问</title></head>"
            "<body style='margin:0;min-height:100vh;display:flex;align-items:center;"
            "justify-content:center;background:#f6f7f2;font-family:system-ui'>"
            "<div style='background:#fff;border-radius:18px;padding:30px 26px;text-align:center;"
            "max-width:340px;box-shadow:0 10px 30px rgba(34,48,31,.14)'>"
            "<div style='font-size:40px'>🔒</div>"
            "<div style='font-size:17px;font-weight:800;margin:8px 0'>审核台仅主机可访问</div>"
            "<div style='color:#777;font-size:13px;line-height:1.7'>请先在手机上登录主机账号，"
            "再从「我的 → 主机管理 → 打开审核台」进入。</div>"
            "<a href='/' style='display:inline-block;margin-top:16px;padding:10px 18px;"
            "border-radius:12px;background:#2f6b45;color:#fff;text-decoration:none;"
            "font-size:14px;font-weight:700'>返回应用</a></div></body></html>")


def print_console_qr(url):
    """在终端打印 ASCII 二维码；编码不支持时静默跳过"""
    try:
        import io

        import qrcode
        qr = qrcode.QRCode(border=2,
                           error_correction=qrcode.constants.ERROR_CORRECT_L)
        qr.add_data(url)
        qr.make(fit=True)
        buf = io.StringIO()
        qr.print_ascii(out=buf, tty=False)
        text = buf.getvalue()
        enc = sys.stdout.encoding or "utf-8"
        text.encode(enc)          # 终端编码不支持就整体跳过，避免打出乱码二维码
        print(text)
        return True
    except Exception:
        return False


def main():
    port = 8000
    # 线上发布环境通过 PORT 环境变量注入端口
    env_port = os.environ.get("PORT")
    if env_port:
        try:
            port = int(env_port)
        except ValueError:
            pass
    if len(sys.argv) > 1:
        try:
            port = int(sys.argv[1])
        except ValueError:
            pass
    os.makedirs(UPLOAD_DIR, exist_ok=True)
    with DB_LOCK:
        d = load_db()
        changed = seed_demo(d)
        changed = seed_feed(d) or changed
        if changed:
            save_db(d)

    httpd = ThreadingHTTPServer(("0.0.0.0", port), Handler)
    ip = local_ip()
    with DB_LOCK:
        _db0 = load_db()
        _inv0 = _active_invite(_db0)
        _has_host = any((u.get("role") == "host") for u in _db0["rows"].get("users") or [])
    share_code = (_inv0 or {}).get("code") or ""
    print("=" * 52)
    print("  🐾 现实版宝可梦 · 局域网协作已启动")
    print("=" * 52)
    print("  本机访问:  http://127.0.0.1:%d" % port)
    phone_url = None
    if ip:
        phone_url = "http://%s:%d" % (ip, port)
        print("  手机访问:  %s   （手机连同一 WiFi）" % phone_url)
        print("  扫码页面:  http://127.0.0.1:%d/qr" % port)
        join_url = phone_url + ("/?invite=" + share_code if share_code else "")
        if print_console_qr(join_url):
            print("  ↑ 手机扫码即可加入（已带分享码）")
        else:
            print("  （终端不支持二维码，浏览器打开上面的 /qr 页面扫码）")
    if not _has_host:
        print("  首次使用:  在任意设备打开应用，按提示创建【主机账号】")
    else:
        print("  分享码:    %s   （成员凭此码注册，主机可在应用内更换）"
              % (share_code or "（暂无，请在主机管理里生成）"))
    print("  审核后台:  http://127.0.0.1:%d/admin   （仅主机账号可进）" % port)
    print("  AI 识别:   %s" % ("已开启（%s）" % VISION_MODEL if ai_enabled()
                              else "未配置（设置 DASHSCOPE_API_KEY 后重启）"))
    print("  数据文件:  %s" % DATA_FILE)
    print("  图片目录:  %s" % UPLOAD_DIR)
    print("=" * 52)
    print("  Ctrl + C 停止")
    # 自动打开浏览器（设置 NO_BROWSER=1 可关闭）
    if os.environ.get("NO_BROWSER") != "1":
        try:
            import webbrowser
            threading.Timer(0.8, lambda: webbrowser.open(
                "http://127.0.0.1:%d" % port)).start()
        except Exception:
            pass
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\n已停止。")
    finally:
        httpd.server_close()


if __name__ == "__main__":
    main()
