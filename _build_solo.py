# -*- coding: utf-8 -*-
"""构建「现实版宝可梦 · 单机版」单文件 HTML。

做法：导入 宝可梦.py 拿到内嵌的 CSS/BODY/SEED_JS/JS，
追加一个"单机数据层"覆盖（localStorage 查询引擎 + IndexedDB 媒体存储），
再整体拼装成一个可直接双击打开的 HTML 文件。

用法：python _build_solo.py
"""
import importlib.util
import os
import sys

BASE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(BASE, "宝可梦.py")
OUT = os.path.join(BASE, "宝可梦单机版.html")

spec = importlib.util.spec_from_file_location("bkmod", SRC)
bk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bk)

CSS = bk.CSS
BODY = bk.BODY
SEED_JS = bk.SEED_JS
JS = bk.JS

# ---------- 针对单机版的文案 / 入口调整 ----------
JS = JS.replace(
    '<button class="btn" onclick="location.href=\'/admin\'">打开审核台</button>',
    '<span class="sub" style="align-self:center">单机版无需审核台</span>')
JS = JS.replace(
    '· 数据文件为 data.json，图片保存在 uploads 目录，备份时一起拷走即可<br>',
    '· 所有数据保存在这台设备的浏览器里（IndexedDB），清除缓存或换设备会丢失<br>')
JS = JS.replace(
    '· 管理审核台位于 /admin（admin.html），可审核医院资质与集资申请',
    '· 单机版不含审核台与多人共享；需要协作请改用服务器版 宝可梦.py')

BODY = BODY.replace('<span class="ic">社区</span>社区', '<span class="ic">🏘️</span>社区')

# ---------- 单机数据层（追加在主 JS 之后，函数声明后者覆盖前者） ----------
SHIM = r"""
/* ============================================================
   单机版数据层：数据存 localStorage，图片存 IndexedDB。
   无需服务器：双击打开即用；清除浏览器数据会清空图鉴与动态。
   ============================================================ */
const SOLO_TABLES = ['pokedex','hospitals','fundraisers','treatments','reviews',
  'stray_reports','donations','posts','post_likes','post_comments','post_reposts','profiles'];
const SOLO_DB_KEY = 'pk_solo_db_v1';
let SOLO_DB = null;

/* 单机版没有服务器账号：跳过登录，固定一个本地身份 */
async function bootAuth(){
  AG.showing = false;
  S.user = { id:'trial-trainer', name:'训练家', avatar:'🐦', bio:'', role:'host', status:'active' };
  return true;
}

/* 单机版只有本地身份，好友功能不可用：覆盖为空实现并给出明确引导 */
async function friendAPI(){
  throw new Error('单机版没有多人账号，好友功能需使用服务器版 宝可梦.py');
}
async function loadFriendSummary(){
  S.friendSummary = { friends:[], incoming:[], outgoing:[], pending_count:0,
    me:{ friend_no:'' }, share_url:null };
}
async function openFriends(){
  openModal(`<h3>👥 好友</h3>
    <div class="notice">单机版只有你这一个本地身份，没有其他人可以互加好友。</div>
    <div class="sub" style="line-height:1.9">想和同学、朋友一起收集，请让主机运行服务器版 <b>宝可梦.py</b>；大家用分享码加入后，就能按昵称或 8 位编号互相查找、加好友。</div>
    <button class="btn" style="margin-top:14px" onclick="closeModal()">知道了</button>`);
}

function _soloInt(v){
  if(v === null || v === undefined || v === '') return null;
  const n = Number(v);
  return Number.isFinite(n) ? n : null;
}
function _soloMatch(row, col, val){
  const cur = row[col];
  const iv = _soloInt(val), ic = _soloInt(cur);
  if(iv !== null && ic !== null) return iv === ic;
  return String(cur === undefined || cur === null ? '' : cur) === String(val === undefined || val === null ? '' : val);
}
function soloSave(){
  try{ localStorage.setItem(SOLO_DB_KEY, JSON.stringify(SOLO_DB)); }
  catch(e){ console.warn('本地存储写入失败', e); }
}
function soloEnsure(){
  if(SOLO_DB) return SOLO_DB;
  let db = null, fresh = false;
  try{ db = JSON.parse(localStorage.getItem(SOLO_DB_KEY) || 'null'); }catch(e){}
  if(!db || !db.rows){ db = { rows:{}, seq:{} }; fresh = true; }
  SOLO_TABLES.forEach(t=>{
    if(!(db.rows[t] instanceof Array)) db.rows[t] = [];
    if(typeof db.seq[t] !== 'number') db.seq[t] = 0;
  });
  if(fresh) soloSeed(db);
  SOLO_DB = db;
  soloSave();
  return db;
}

/* 与服务器 /api/query 相同语义的本地查询引擎（Supabase 风格链式调用） */
function dbf(t){ return soloDB(t); }
function soloDB(table){
  const q = { table, op:'select', filters:[], orderBy:null, limitN:null, mode:null, payload:null, count:false };
  const run = async ()=>{
    try{
      const db = soloEnsure();
      const rows = db.rows[table] || [];
      if(q.op === 'select'){
        let out = rows.map(r=>Object.assign({}, r));
        q.filters.forEach(f=>{ out = out.filter(r=>_soloMatch(r, f[0], f[1])); });
        if(q.orderBy && q.orderBy.col){
          const col = q.orderBy.col, asc = q.orderBy.asc;
          out.sort((a,b)=>{
            const x = a[col], y = b[col];
            const nx = parseFloat(x), ny = parseFloat(y);
            let c;
            if(nx !== null && ny !== null && String(x).trim() !== '' && String(y).trim() !== '' && Number.isFinite(nx) && Number.isFinite(ny)) c = nx - ny;
            else c = String(x == null ? '' : x).localeCompare(String(y == null ? '' : y), 'zh');
            return asc ? c : -c;
          });
        }
        const total = out.length;
        if(typeof q.limitN === 'number' && q.limitN >= 0) out = out.slice(0, q.limitN);
        if(q.mode === 'single'){
          if(!out.length) return { data:null, count:total, error:{ message:'没有找到记录' } };
          return { data:out[0], count:total, error:null };
        }
        if(q.mode === 'maybe') return { data:out[0] || null, count:total, error:null };
        return { data:out, count:total, error:null };
      }
      if(q.op === 'insert'){
        const items = Array.isArray(q.payload) ? q.payload : [q.payload || {}];
        const created = [];
        items.forEach(it=>{
          it = Object.assign({}, it);
          db.seq[table] = (db.seq[table] || 0) + 1;
          const row = Object.assign({ id: db.seq[table] }, it);
          if(!row.created_at) row.created_at = new Date().toISOString();
          if(!('owner_id' in row)) row.owner_id = 'trial-trainer';
          rows.push(row);
          created.push(Object.assign({}, row));
        });
        soloSave();
        return { data: Array.isArray(q.payload) ? created : created[0], count:created.length, error:null };
      }
      if(q.op === 'update'){
        const patch = q.payload || {};
        const hit = [];
        rows.forEach(r=>{
          if(q.filters.every(f=>_soloMatch(r, f[0], f[1]))){ Object.assign(r, patch); hit.push(Object.assign({}, r)); }
        });
        soloSave();
        return { data:hit, count:hit.length, error:null };
      }
      if(q.op === 'delete'){
        const keep = [], removed = [];
        rows.forEach(r=>{
          if(q.filters.every(f=>_soloMatch(r, f[0], f[1]))) removed.push(Object.assign({}, r));
          else keep.push(r);
        });
        db.rows[table] = keep;
        soloSave();
        return { data:removed, count:removed.length, error:null };
      }
      return { data:null, error:{ message:'未知的操作：' + q.op } };
    }catch(e){
      console.warn('数据操作失败', e);
      return { data:null, error:{ message:(e && e.message) || String(e) } };
    }
  };
  const b = {
    select(){ return b; },
    insert(row){ q.op='insert'; q.payload=row; return b; },
    update(patch){ q.op='update'; q.payload=patch; return b; },
    delete(){ q.op='delete'; return b; },
    eq(c,v){ q.filters.push([c,v]); return b; },
    order(col,opt){ q.orderBy = { col, asc: !(opt && opt.ascending === false) }; return b; },
    limit(n){ q.limitN = n; return b; },
    single(){ q.mode='single'; return b; },
    maybeSingle(){ q.mode='maybe'; return b; },
    then(res,rej){ return run().then(res, rej); }
  };
  return b;
}

/* ---- 媒体：图片/视频存 IndexedDB（大容量），返回 local:// 键 ---- */
const IDB_NAME = 'pk_solo_media';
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
function idbPut(key, value){
  return new Promise((res,rej)=>{
    const r = indexedDB.open(IDB_NAME, 1);
    r.onupgradeneeded = ()=>{ const d=r.result; if(!d.objectStoreNames.contains('files')) d.createObjectStore('files'); };
    r.onsuccess = ()=>{
      const d = r.result;
      if(!d.objectStoreNames.contains('files')){ d.close(); return rej(new Error('存储初始化失败')); }
      const tx = d.transaction('files','readwrite');
      tx.objectStore('files').put(value, key);
      tx.oncomplete = ()=>{ d.close(); res(true); };
      tx.onerror = ()=>rej(tx.error);
    };
    r.onerror = ()=>rej(r.error);
  });
}
/* 照片压缩（抠图除外，抠图要保留透明通道） */
async function soloCompress(file){
  const url = await new Promise((res,rej)=>{
    const fr = new FileReader(); fr.onload = ()=>res(fr.result); fr.onerror = ()=>rej(fr.error);
    fr.readAsDataURL(file);
  });
  const img = await new Promise((res,rej)=>{
    const i = new Image(); i.onload = ()=>res(i); i.onerror = ()=>rej(new Error('图片解析失败'));
    i.src = url;
  });
  const MAX = 1000;
  let w = img.naturalWidth || MAX, h = img.naturalHeight || MAX;
  const sc = Math.min(1, MAX / Math.max(w, h));
  w = Math.max(1, Math.round(w * sc)); h = Math.max(1, Math.round(h * sc));
  const c = document.createElement('canvas'); c.width = w; c.height = h;
  c.getContext('2d').drawImage(img, 0, 0, w, h);
  const out = c.toDataURL('image/jpeg', 0.82);
  const bin = atob(out.split(',')[1]);
  const buf = new Uint8Array(bin.length);
  for(let i = 0; i < bin.length; i++) buf[i] = bin.charCodeAt(i);
  return new Blob([buf], { type:'image/jpeg' });
}
async function uploadFile(file, folder){
  if(!file) throw new Error('没有收到文件');
  const key = 'm' + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
  let blob = file;
  if(folder !== 'cutout' && /image\/(png|jpeg|jpg|webp)/i.test(file.type || '')){
    try{ blob = await soloCompress(file); }catch(e){ blob = file; }
  }
  await idbPut(key, blob);
  return 'local://' + key;
}
/* 覆盖原 mediaURL：local:// 从 IndexedDB 取；emoji: 直接画封面 */
async function mediaURL(path){
  if(!path) return null;
  if(/^data:/i.test(path)) return path;
  if(/^https?:/i.test(path)) return path;
  if(path.indexOf('emoji:') === 0) return EMOJI_COVER(path.slice(6));
  if(path.indexOf('local://') === 0){
    if(mediaCache.has(path)) return mediaCache.get(path);
    const blob = await idbGet(path.slice(8));
    if(!blob) return null;
    const url = URL.createObjectURL(blob);
    mediaCache.set(path, url);
    return url;
  }
  return path;
}

/* ---- 首次打开的示例数据（与服务器版一致） ---- */
function soloSeed(db){
  const now = Date.now(), H = 3600000;
  const iso = ms => new Date(ms).toISOString();
  const add = (t, row)=>{ db.seq[t] = (db.seq[t] || 0) + 1; row = Object.assign({ id: db.seq[t] }, row); db.rows[t].push(row); return row.id; };

  [['橘子','常见','毛茸茸','在小区花坛边遇到的橘猫，看见我就翻肚皮。','🐱',31.2304,121.4737],
   ['旺财','常见','元气','楼下便利店门口的小狗，尾巴摇得像螺旋桨。','🐶',31.2280,121.4690],
   ['团子','少见','圆滚','公园长椅下的白兔，耳朵上有一撮灰毛。','🐰',31.2350,121.4800]]
  .forEach((s,i)=>{
    add('pokedex', { owner_id:'trial-trainer', name:s[0], rarity:s[1], element:s[2],
      description:s[3], photo_path:'emoji:'+s[4], cutout_path:null, card_path:null,
      lat:s[5], lng:s[6], place:'示例地点', created_at:iso(now - i*H) });
  });

  add('profiles', { owner_id:'trial-trainer', name:'训练家', avatar:'🐦', bio:'城市小动物观察员 · 图鉴收集爱好者 🐾' });
  const p1 = add('posts', { owner_id:'trial-trainer', author_name:'训练家', author_avatar:'🐦',
    text:'下班路上在天桥下遇到一只超亲人的橘猫，蹭了我一裤腿的毛！当场收服进图鉴啦～',
    photos:['emoji:🐱'], pet_id:1, pet_name:'大橘队长', type:'post', ref_post_id:null, created_at:iso(now - 2*H) });
  const p2 = add('posts', { owner_id:'demo-user-1', author_name:'训练家小鹿', author_avatar:'🦌',
    text:'小区花坛来了一家三口刺猬！刺猬妈妈带着俩娃过马路，整条路的车都停下来等它们先走，太暖了 🦔',
    photos:['emoji:🦔','emoji:🌿'], pet_id:null, pet_name:null, type:'post', ref_post_id:null, created_at:iso(now - 5*H) });
  const p3 = add('posts', { owner_id:'demo-user-2', author_name:'训练家阿黄', author_avatar:'🐕',
    text:'清晨江边跑步偶遇白鹭捕鱼，站在栈道看了十分钟全程，比什么治愈视频都管用 ✨',
    photos:['emoji:🦢','emoji:🌅','emoji:💧'], pet_id:null, pet_name:null, type:'post', ref_post_id:null, created_at:iso(now - 9*H) });
  add('posts', { owner_id:'demo-user-1', author_name:'训练家小鹿', author_avatar:'🦌',
    text:'太可爱了！下次蹲点带我一个 🙋', photos:[], pet_id:null, pet_name:null,
    type:'repost', ref_post_id:p1, created_at:iso(now - 1*H) });
  [[p1,'demo-user-1','训练家小鹿','🦌'],[p1,'demo-user-2','训练家阿黄','🐕'],
   [p2,'trial-trainer','训练家','🐦'],[p2,'demo-user-2','训练家阿黄','🐕'],
   [p3,'trial-trainer','训练家','🐦']]
  .forEach(x=>{ add('post_likes', { post_id:x[0], owner_id:x[1], liker_name:x[2], liker_avatar:x[3] }); });
  [[p1,'demo-user-1','训练家小鹿','🦌','橘猫是不是就是图鉴里那只大橘队长！'],
   [p1,'demo-user-2','训练家阿黄','🐕','裤腿上的毛就是收服凭证哈哈'],
   [p2,'trial-trainer','训练家','🐦','排队让行的司机们也很棒 👍']]
  .forEach(x=>{ add('post_comments', { post_id:x[0], owner_id:x[1], commenter_name:x[2], commenter_avatar:x[3], content:x[4] }); });
  add('post_reposts', { post_id:p1, owner_id:'demo-user-1', reposter_name:'训练家小鹿' });
}

/* ---- 自检：URL 带 ?solo_test=1 时跑一遍增删改查，结果写进页面标题 ---- */
(async function(){
  if(location.search.indexOf('solo_test') < 0) return;
  const out = [];
  const ok = (name, cond)=>{ out.push(name + ':' + (cond ? 'PASS' : 'FAIL')); };
  try{
    localStorage.removeItem(SOLO_DB_KEY);
    SOLO_DB = null;
    const db = soloEnsure();
    ok('seed_pokedex', db.rows.pokedex.length === 3);
    ok('seed_posts', db.rows.posts.length === 4);
    const ins = await dbf('pokedex').insert({ name:'测试精灵', photo_path:'emoji:🐸' });
    ok('insert_id', ins.data && ins.data.id === 4);
    const sel = await dbf('pokedex').select('*').eq('id', 4).maybeSingle();
    ok('select_eq', sel.data && sel.data.name === '测试精灵');
    const upd = await dbf('pokedex').update({ name:'改名精灵' }).eq('id', 4).select();
    ok('update', upd.data.length === 1 && upd.data[0].name === '改名精灵');
    const del = await dbf('pokedex').delete().eq('id', 4);
    ok('delete', del.data.length === 1 && db.rows.pokedex.length === 3);
    const ord = await dbf('posts').select('*').order('created_at', { ascending:false }).limit(2);
    ok('order_limit', ord.data.length === 2 && ord.data[0].created_at >= ord.data[1].created_at);
    const sin = await dbf('profiles').select('*').eq('owner_id','trial-trainer').maybeSingle();
    ok('profile', sin.data && sin.data.name === '训练家');
    const f = new File([new Blob(['x'])], 't.png', { type:'image/png' });
    const path = await uploadFile(f, 'cutout');
    const back = await idbGet(path.slice(8));
    ok('idb_roundtrip', !!back);
  }catch(e){ out.push('EXCEPTION:' + (e && e.message || e)); }
  const allPass = out.every(s=>s.endsWith('PASS'));
  document.title = (allPass ? 'SOLO_TEST_ALL_PASS' : 'SOLO_TEST_FAILED') + ' | ' + out.join(' ');
  const pre = document.createElement('pre');
  pre.id = 'soloProbe';
  pre.textContent = out.join('\n');
  pre.style.cssText = 'position:fixed;top:0;left:0;z-index:9999;background:#fff;color:#000;font-size:12px;padding:8px;max-width:90vw;white-space:pre-wrap';
  document.body.appendChild(pre);
})();
"""

html = "".join([
    "<!DOCTYPE html>\n<html lang=\"zh-CN\">\n<head>\n",
    "<meta charset=\"utf-8\">\n",
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, viewport-fit=cover\">\n",
    "<title>现实版宝可梦 · 单机版</title>\n",
    "<script>\n  window._TMapSecurityConfig = { serviceHost: '' };\n</script>\n",
    "<script src=\"https://map.qq.com/api/gljs?v=1.exp\"></script>\n",
    "<style>\n", CSS, "\n</style>\n</head>\n<body>\n",
    BODY, "\n<script>\n", SEED_JS, "\n", JS, "\n", SHIM, "\n</script>\n</body>\n</html>\n",
])

with open(OUT, "w", encoding="utf-8") as f:
    f.write(html)

size_kb = os.path.getsize(OUT) / 1024
print("OK %s  %.1f KB" % (OUT, size_kb))
