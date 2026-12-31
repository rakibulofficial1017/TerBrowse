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

# ===================================================================== built-ins and NaN / Infinity (core-js on reddit's login page crashed on these)
def value(code):
    html = "<html><body><p>x</p></body></html>"
    helper.STYLES.clear(); helper.set_viewport(100, 30)
    doc = helper.parse_html_to_terminal(html)
    dom = jsengine.attach_dom(doc, helper, url="https://example.com/"); dom.start()
    return dom.engine.run("(function(){ return " + code + "; })()"), dom
for name, code, want in (
    ("String.fromCodePoint(NaN) is a RangeError, not a crash", "(function(){ try { String.fromCodePoint(NaN); } catch (e) { return e.name; } })()", "RangeError"),
    ("(1.5).toFixed(NaN) is 2 digits-or-0 like a browser", "(1.5).toFixed(NaN)", "2"),
    ("'abc'.at(Infinity) is undefined", "String(''.concat('abc').at(Infinity))", "undefined"),
    ("[1,2,3].at(NaN) is the first element", "[1,2,3].at(NaN)", 1.0),
    ("[1,2,3].lastIndexOf(3, Infinity)", "[1,2,3].lastIndexOf(3, Infinity)", 2.0),
    ("'abc'.indexOf('c', Infinity) is -1", "'abc'.indexOf('c', Infinity)", -1.0),
    ("'abc'.padStart(Infinity) is a RangeError", "(function(){ try { 'abc'.padStart(Infinity); } catch (e) { return e.name; } })()", "RangeError"),
    ("'ab'.repeat(1e21) is a RangeError", "(function(){ try { 'ab'.repeat(1e21); } catch (e) { return e.name; } })()", "RangeError"),
    ("''.repeat(1e21) is empty", "''.repeat(1e21).length", 0.0),
    ("JSON.stringify with NaN spacing", "JSON.stringify({a:1}, null, NaN)", '{"a":1}'),
    ("new Date(Date.UTC(1e300)) is invalid, not a crash", "String(new Date(Date.UTC(1e300)).getTime())", "NaN"),
    ("(1).toExponential(Infinity) is a RangeError", "(function(){ try { (1).toExponential(Infinity); } catch (e) { return e.name; } })()", "RangeError"),
    ("Object.create(null, NaN) works", "typeof Object.create(null, NaN)", "object"),
    ("BigInt.asUintN(NaN, 5n) is 0n", "String(BigInt.asUintN(NaN, 5n))", "0"),
):
    try:
        got, _ = value(code)
        check(name, got == want, got)
    except Exception as exc:
        check(name, False, f"{type(exc).__name__}: {exc}")

# the fuzzer: every built-in, with NaN / Infinity / huge / negative arguments, must fail only the way JavaScript does (a JS error)
import json, resource
try: resource.setrlimit(resource.RLIMIT_AS, (3 * 2**30, 3 * 2**30))
except Exception: pass
_, dom = value("1")
eng = dom.engine
listing = eng.run("""(function(){
  var out = [], seen = [];
  var skip = {eval:1, setTimeout:1, setInterval:1, alert:1, confirm:1, prompt:1, open:1, close:1, print:1, stop:1, focus:1, blur:1, requestAnimationFrame:1, queueMicrotask:1,
              postMessage:1, fetch:1, XMLHttpRequest:1, WebSocket:1, Worker:1, importScripts:1};
  function walk(path, obj, depth){
    if (obj === null || (typeof obj !== 'object' && typeof obj !== 'function') || depth > 2 || seen.indexOf(obj) >= 0) return;
    seen.push(obj);
    var names; try { names = Object.getOwnPropertyNames(obj); } catch (e) { return; }
    names.forEach(function(n){
      if (skip[n] || n === 'constructor' || n === 'caller' || n === 'arguments') return;
      var v; try { v = obj[n]; } catch (e) { return; }
      if (typeof v === 'function') out.push(path + '.' + n);
      if (v && (typeof v === 'object' || typeof v === 'function')) walk(path + '.' + n, v, depth + 1);
    });
  }
  ['Object','Function','Array','String','Number','Boolean','Symbol','Math','JSON','Reflect','Date','RegExp','Map','Set','WeakMap','WeakSet','Promise','ArrayBuffer','DataView',
   'Uint8Array','Int8Array','Uint16Array','Int16Array','Uint32Array','Int32Array','Float32Array','Float64Array','Uint8ClampedArray','BigInt','Error','Intl','TextEncoder','TextDecoder',
   'URL','URLSearchParams','Proxy','Atomics','encodeURIComponent','decodeURIComponent','escape','unescape','parseInt','parseFloat','isNaN','isFinite','btoa','atob'].forEach(function(n){
    var v; try { v = globalThis[n]; } catch (e) { return; }
    if (v === undefined) return;
    if (typeof v === 'function') out.push(n);
    walk(n, v, 0);
  });
  return JSON.stringify(out);
})()""")
paths = json.loads(listing)
THIS = {"Array": "[1,2,3,4]", "String": "'hello world'", "Number": "123.456", "Date": "new Date(0)", "RegExp": "/a(b)?/g", "Map": "new Map([[1,2]])", "Set": "new Set([1,2])",
        "ArrayBuffer": "new ArrayBuffer(8)", "DataView": "new DataView(new ArrayBuffer(8))", "Promise": "Promise.resolve(1)", "BigInt": "10n", "Boolean": "true", "Symbol": "Symbol('s')",
        "URL": "new URL('https://a.b/c?d=1')", "URLSearchParams": "new URLSearchParams('a=1')", "Function": "function(a,b){return a}", "Object": "({a:1})", "Error": "new Error('e')"}
for ta in ("Uint8Array", "Int8Array", "Uint16Array", "Int16Array", "Uint32Array", "Int32Array", "Float32Array", "Float64Array", "Uint8ClampedArray"): THIS[ta] = f"new {ta}(6)"
ARGS = ["NaN", "Infinity", "-Infinity", "undefined", "-1", "1e21", "-0", "2147483648", "4294967296", "NaN,NaN", "0,NaN", "NaN,1", "1,NaN", "1,Infinity", "-Infinity,Infinity",
        "NaN,NaN,NaN", "null,NaN", "'a',NaN", "1,2,NaN", "NaN,undefined", "undefined,NaN", "0.5", "-0.5", "1e300", "1,-Infinity"]
crashes = {}
for path in paths:
    root = path.split(".")[0]
    this = THIS.get(root, "undefined") if ".prototype." in path else ".".join(path.split(".")[:-1])
    for args in ARGS:
        try:
            with jsengine.js_time_budget(1.5):
                eng.run(f"(function(){{ try {{ var f = {path}; f.apply({this}, [{args}]); }} catch (e) {{}} }})()")
        except (jsengine.JSBudgetExceeded, RecursionError):
            pass
        except Exception as exc:
            crashes.setdefault((type(exc).__name__, str(exc)[:60]), []).append(f"{path}({args})")
check(f"fuzz: {len(paths)} built-ins x {len(ARGS)} edge-case argument sets raise only JavaScript errors", not crashes, str({k: v[:3] for k, v in crashes.items()}))

# ===================================================================== browser classes and objects, loaded when a script mentions just one of them
def only(code):
    got, _ = value(code); return got
check("CharacterData exists (the Reddit ReferenceError)", only("typeof CharacterData") == "function")
check("text nodes are CharacterData, elements are not", only("(document.createTextNode('t') instanceof CharacterData) + ':' + (document.body instanceof CharacterData)") == "true:false")
check("comments are real: nodeType 8, #comment, own data", only("(function(){ var c = document.createComment('hi'); return c.nodeType + c.nodeName + c.data; })()") == "8#commenthi")
def drawn(script):
    helper.STYLES.clear(); helper.set_viewport(100, 30)
    d = helper.parse_html_to_terminal("<html><body><p id=x>shown</p><script>" + script + "</script></body></html>")
    jsengine.attach_dom(d, helper, url="https://example.com/").start()
    return helper.visible(str(d))
shown = drawn("var c = document.createComment('secret'); document.getElementById('x').appendChild(c); c.data = 'still secret';")
check("a comment's text is never drawn (even after being changed)", "shown" in shown and "secret" not in shown, shown)
shown = drawn("document.getElementById('x').appendChild(document.createTextNode(' visible text'));")
check("(control) a text node IS drawn", "visible text" in shown, shown)
check("Comment instanceof", only("document.createComment('c') instanceof Comment") is True)
check("screen.orientation.type is a string (…includes('landscape'))", only("screen.orientation.type.includes('landscape')") is True)
check("document.domain is the host", only("document.domain") == "example.com")
check("PointerEvent is a MouseEvent", only("(new PointerEvent('pointerdown', {pointerType: 'mouse'})).pointerType + ((new PointerEvent('x')) instanceof MouseEvent)") == "mousetrue")
check("HTMLVideoElement / HTMLMediaElement", only("(document.createElement('video') instanceof HTMLVideoElement) && (document.createElement('audio') instanceof HTMLMediaElement)") is True)
check("Intl.Segmenter splits sentences", only("Array.from(new Intl.Segmenter('en', {granularity: 'sentence'}).segment('One. Two!')).length") == 2.0)
check("performance.timing, visualViewport, document.fonts exist", only("typeof performance.timing.navigationStart + typeof visualViewport.width + typeof document.fonts.ready.then") == "numbernumberfunction")

# ===================================================================== syntax errors say where they are
_, dom = value("1")
dom.engine.run("var a = 1;\nvar s = 'unterminated\nvar b = 2;")
msg = " ".join(text for _l, text in dom.console)
check("a syntax error names the line and column, with the text around it", "line 2" in msg and "column" in msg and "unterminated" in msg and "<<HERE>>" in msg, msg)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
