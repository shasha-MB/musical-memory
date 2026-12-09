# -*- coding: utf-8 -*-
"""现实版宝可梦 · 增强抠图本地服务

只在 127.0.0.1 提供静态文件：HTML、engine/ 里的 ONNX 运行时与模型。
不联网、不上传任何照片；照片和模型始终留在这台电脑。
关掉这个窗口即停止服务。

不改这个脚本也能用：直接双击 宝可梦单机版.html 仍是原来的本地抠图，
只是「增强抠图」会提示需要通过本启动脚本打开。
"""
import os
import sys
import threading
import webbrowser
from http.server import ThreadingHTTPServer, SimpleHTTPRequestHandler
from urllib.parse import quote

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = 8777
PAGE = '宝可梦单机版.html'


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=ROOT, **kwargs)

    def guess_type(self, path):
        low = path.lower()
        if low.endswith('.mjs') or low.endswith('.js'):
            return 'text/javascript; charset=utf-8'
        if low.endswith('.wasm'):
            return 'application/wasm'
        if low.endswith('.onnx'):
            return 'application/octet-stream'
        return super().guess_type(path)

    def end_headers(self):
        # 故意不加 COOP/COEP：模型以单线程 wasm 运行，无需 SharedArrayBuffer，
        # 这样页面里原有的 map.qq.com 等外部脚本不会被拦截。
        self.send_header('Cache-Control', 'no-cache')
        super().end_headers()

    def log_message(self, *args):
        pass


def main():
    os.chdir(ROOT)
    model = os.path.join(ROOT, 'engine', 'u2netp.onnx')
    runtime = os.path.join(ROOT, 'engine', 'ort.bundle.min.mjs')
    ready = os.path.isfile(model) and os.path.isfile(runtime)

    url = 'http://127.0.0.1:%d/%s' % (PORT, quote(PAGE))
    print('=' * 58)
    print('  现实版宝可梦 · 增强抠图（本地服务）')
    print('  本机地址：' + url)
    print('  所有照片与模型都留在这台电脑，不联网、不外传。')
    if ready:
        print('  增强模型：已就绪（首次打开需加载约 5MB）')
    else:
        print('  [提示] engine/ 里缺少模型或运行时，增强抠图会自动回退到本地算法')
    print('  关闭本窗口即停止服务。')
    print('=' * 58)
    sys.stdout.flush()

    try:
        srv = ThreadingHTTPServer(('127.0.0.1', PORT), Handler)
    except OSError as e:
        print('端口 %d 被占用（可能已经开过一个）：%s' % (PORT, e))
        print('直接在浏览器打开 ' + url + ' 即可；或关掉旧窗口再试。')
        webbrowser.open(url)
        input('按回车关闭…')
        return

    threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()


if __name__ == '__main__':
    main()
