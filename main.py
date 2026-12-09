"""发布沙箱启动入口：转发到 宝可梦.py（PORT 环境变量由沙箱注入）。"""
import runpy

runpy.run_path("宝可梦.py", run_name="__main__")
