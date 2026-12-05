"""Checks two fixes in the JavaScript engine (found on reddit's login page).   Run:  python test_js_fixes.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, jsengine

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{extra}]" if extra and not cond else ""))

def run(*scripts, body="<p>page text</p>"):
    html = "<html><body>" + body + "".join(f"<script>{s}</script>" for s in scripts) + "</body></html>"
    helper.STYLES.clear(); helper.set_viewport(100, 30)
    doc = helper.parse_html_to_terminal(html)
    dom = jsengine.attach_dom(doc, helper, url="https://example.com/")
    dom.start()
    return [text for _lvl, text in dom.console], helper.visible(str(doc))

for name, js, want in (
    ("Proxy around a function can be called", "console.log(new Proxy(function(a){ return a + 1; }, {})(41));", "42"),
    ("Proxy 'apply' trap runs", "console.log(new Proxy(function(){}, {apply: function(){ return 'trapped'; }})());", "trapped"),
    ("Proxy around a class can be constructed", "var C = new Proxy(class X { constructor(){ this.v = 7; } }, {}); console.log(new C().v);", "7"),
    ("Proxy around an object still works", "console.log(new Proxy({a: 1}, {}).a);", "1"),
    ("Proxy 'construct' trap runs", "var P = new Proxy(function(){}, {construct: function(){ return {made: 'yes'}; }}); console.log(new P().made);", "yes"),
    ("typeof a callable Proxy is 'function'", "console.log(typeof new Proxy(function(){}, {}));", "function"),
):
    logs, _ = run(js)
    check(name, want in logs, logs)

# an interpreter bug in one script is reported, and the page and the other scripts carry on
orig = jsengine.JSProxy.__init__
def broken(self, target, handler): raise TypeError("simulated interpreter bug")
jsengine.JSProxy.__init__ = broken
try:
    logs, shown = run("new Proxy({}, {});", "console.log('second script ran');")
finally:
    jsengine.JSProxy.__init__ = orig
check("a Python-level bug in a script is logged, not fatal", any("InternalError" in l and "simulated" in l for l in logs), logs)
check("...later scripts still run", "second script ran" in logs, logs)
check("...and the page still draws", "page text" in shown, shown)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
