"""Checks the Reddit adapter with canned JSON (no network).   Run:  python test_reddit.py"""
import json, os, sys, tempfile, time, urllib.parse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, reddit

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{extra}]" if extra and not cond else ""))

NOW = time.time()
def post(**kw):
    d = {"title": "Hello <world>", "author": "alice", "subreddit": "python", "score": 1234, "num_comments": 56, "created_utc": NOW - 7200,
         "permalink": "/r/python/comments/abc/hello/", "url": "https://www.reddit.com/r/python/comments/abc/hello/", "is_self": True,
         "selftext": "Body text\n\nmore words here", "domain": "self.python"}
    d.update(kw); return {"kind": "t3", "data": d}
LISTING = {"kind": "Listing", "data": {"after": "t3_zzz", "children": [
    post(stickied=True, link_flair_text="Discussion"),
    post(title="A link post", author="bob", score=15000, num_comments=3, created_utc=NOW - 86400 * 3, permalink="/r/python/comments/def/a_link/",
         url="https://example.com/article", is_self=False, selftext="", domain="example.com", over_18=True)]}}
def comment(author, body, replies="", **kw):
    d = {"author": author, "score": 10, "created_utc": NOW - 600, "body_html": f'<div class="md"><p>{body}</p></div>', "body": body, "replies": replies}
    d.update(kw); return {"kind": "t1", "data": d}
THREAD = [
    {"kind": "Listing", "data": {"children": [post(selftext_html='<div class="md"><p>Post <b>body</b><script>bad()</script><a href="/r/x/">sub</a></p></div>', num_comments=3)]}},
    {"kind": "Listing", "data": {"children": [
        comment("carol", "Top comment", {"kind": "Listing", "data": {"children": [comment("dave", "Nested reply"), {"kind": "more", "data": {"count": 5}}]}}, is_submitter=True),
        {"kind": "more", "data": {"count": 2}}]}}]
SEARCH = {"kind": "Listing", "data": {"after": None, "children": [post(title="Found it")]}}
USER = {"kind": "Listing", "data": {"after": None, "children": [post(title="Their post"), comment("alice", "Their comment", subreddit="python", link_title="Some thread", permalink="/r/python/comments/q/s/c1/")]}}

class Fake:
    def __init__(self, url, body, status=200, final=None):
        self._u, self._b, self.status, self.code = final or url, (body if isinstance(body, bytes) else body.encode()), status, status; self.headers = {}
    def geturl(self): return self._u
    def read(self, n=-1): return self._b
    def __enter__(self): return self
    def __exit__(self, *a): return False

REAL_CURL = reddit._curl_json
reddit._curl_json = lambda *a, **k: None                  # (tests that want curl set their own)
SEEN = []
def run(table, url):
    """table: list of (substring of the request address -- or a function (address, headers, kind) -> bool, (payload, status, final-url or None))."""
    calls = []
    del SEEN[:]
    with tempfile.TemporaryDirectory() as d:
        loader = router.Loader(router.Profile(d))
        def fake_open(u, method="GET", body=None, headers=None, referer=None, kind="document", timeout=20):
            calls.append(u)
            SEEN.append((u, dict(headers or {}), kind))
            for sub, (payload, status, final) in table:
                if (sub(u, headers or {}, kind) if callable(sub) else sub in u):
                    return Fake(u, payload if isinstance(payload, str) else json.dumps(payload), status, final)
            raise OSError("unexpected request " + u)
        loader._open = fake_open
        return loader.load(url), calls
def text_of(html, cols=100):
    helper.STYLES.clear(); helper.set_viewport(cols, 40)
    return "\n".join(helper.visible(l).rstrip() for l in str(helper.parse_html_to_terminal(html)).split("\n"))

# ===================================================================== routes
P = urllib.parse.urlsplit
for url, want in (("https://www.reddit.com/", ("listing", "/.json", "/")), ("https://old.reddit.com/r/python", ("listing", "/r/python/.json", "/r/python/")),
                  ("https://www.reddit.com/r/python/new/", ("listing", "/r/python/new.json", "/r/python/new/")), ("https://www.reddit.com/top", ("listing", "/top.json", "/top/")),
                  ("https://www.reddit.com/r/python/comments/abc/hello/", ("thread", "/r/python/comments/abc/hello.json", "/r/python/comments/abc/hello/")),
                  ("https://www.reddit.com/comments/abc", ("thread", "/comments/abc.json", "/comments/abc/")),
                  ("https://www.reddit.com/user/alice", ("user", "/user/alice/overview.json", "/user/alice/")),
                  ("https://www.reddit.com/u/alice/submitted/", ("user", "/user/alice/submitted.json", "/user/alice/submitted/")),
                  ("https://www.reddit.com/search?q=x", ("search", "/search.json", "/search/")), ("https://www.reddit.com/r/python/search/?q=x", ("search", "/r/python/search.json", "/r/python/search/"))):
    check(f"route {url.split('reddit.com')[1] or '/'}", reddit.route(P(url)) == want, reddit.route(P(url)))
for url in ("https://www.reddit.com/login", "https://www.reddit.com/settings", "https://www.reddit.com/gallery/abc", "https://www.reddit.com/r/python/about/rules"):
    check(f"no route for {url.split('reddit.com')[1]} (left to the ordinary loader)", reddit.route(P(url)) is None)

# ===================================================================== a subreddit
r, calls = run([("/r/python/.json", (LISTING, 200, None))], "https://old.reddit.com/r/python?sort=new")
check("subreddit: asks www.reddit.com for the .json, with raw_json and a limit", len(calls) == 1 and calls[0].startswith("https://www.reddit.com/r/python/.json?raw_json=1") and "limit=40" in calls[0] and "sort=new" in calls[0], calls)
check("subreddit: canonical www.reddit.com address", r.url.startswith("https://www.reddit.com/r/python/"), r.url)
check("subreddit: titles escaped, linked to the comments page", "Hello &lt;world&gt;" in r.html and 'href="https://www.reddit.com/r/python/comments/abc/hello/"' in r.html)
check("subreddit: score, comments, author, age", "▲ 1.2k" in r.html and "56 comments" in r.html and "u/alice" in r.html and "2h ago" in r.html)
check("subreddit: pinned / flair / NSFW tags", "[pinned]" in r.html and "[Discussion]" in r.html and "[NSFW]" in r.html)
check("subreddit: external link shown with its address", 'href="https://example.com/article"' in r.html and "example.com" in r.html)
check("subreddit: self text snippet", "Body text more words here" in r.html)
check("subreddit: sort links", 'href="https://www.reddit.com/r/python/top/"' in r.html and 'href="https://www.reddit.com/r/python/new/"' in r.html)
check("subreddit: next page keeps going from 'after'", "after=t3_zzz" in r.html and "count=2" in r.html and "sort=new" in r.html)
check("subreddit: search box searches inside it", "restrict_sr" in r.html and "/r/python/search" in r.html)
shown = text_of(r.html)
check("subreddit: reads cleanly in the terminal", "R/PYTHON" in shown.upper() and "A link post" in shown and "Next page" in shown)
r, calls = run([("/top.json", (LISTING, 200, None))], "https://www.reddit.com/top/?t=week")
check("top: time filter forwarded and offered", "t=week" in calls[0] and "top/?t=day" in r.html)
r, _ = run([("/.json", (LISTING, 200, None))], "https://www.reddit.com/")
check("front page works", r.title == "Reddit" and "A link post" in r.html)

# ===================================================================== a thread
r, calls = run([("/comments/abc/hello.json", (THREAD, 200, None))], "https://www.reddit.com/r/python/comments/abc/hello/")
check("thread: asks for many comments", "limit=500" in calls[0], calls[0])
check("thread: title, post text, nested comments", "Hello" in r.title and "Post <b>body</b>" in r.html and "Top comment" in r.html and "Nested reply" in r.html)
check("thread: post html is sanitised", "<script" not in r.html and "bad()" not in r.html)
check("thread: links inside comments keep working", 'href="/r/x/"' in r.html)
check("thread: OP tag, 'more' counts summed", "[OP]" in r.html and "5 more replies not shown" in r.html and "2 more replies not shown" in r.html)
check("thread: comment sort links", "sort=top" in r.html and "[best]" not in r.html)
shown = text_of(r.html)
check("thread: nesting is visible when drawn", shown.index("Top comment") < shown.index("Nested reply") and "u/dave" in shown)
r, _ = run([("/comments/abc/hello.json", (THREAD, 200, None))], "https://www.reddit.com/r/python/comments/abc/hello/?sort=top")
check("thread: current sort is marked", "[top]" in r.html)
# depth and size limits
deep = comment("x", "leaf")
for i in range(12): deep = comment(f"u{i}", f"level {i}", {"kind": "Listing", "data": {"children": [deep]}})
r, _ = run([("/comments/abc.json", ([THREAD[0], {"kind": "Listing", "data": {"children": [deep]}}], 200, None))], "https://www.reddit.com/comments/abc/")
check("deep threads are cut off with a count", "level 11" in r.html and "more repl" in r.html and "level 0<" not in r.html and "leaf" not in r.html)
many = {"kind": "Listing", "data": {"children": [comment(f"u{i}", f"c{i}") for i in range(400)]}}
r, _ = run([("/comments/abc.json", ([THREAD[0], many], 200, None))], "https://www.reddit.com/comments/abc/")
check("huge threads are capped", r.html.count("<li>") <= reddit.MAX_COMMENTS + 5 and "more repl" in r.html, r.html.count("<li>"))
r, _ = run([("/comments/abc.json", ("{}", 200, None))], "https://www.reddit.com/comments/abc/")
check("a thread answer that isn't a thread gives an error page", "give this page" in r.html)

# ===================================================================== search and users
r, calls = run([("/search.json", (SEARCH, 200, None))], "https://www.reddit.com/search?q=cats+and+dogs&sort=new")
check("search: query forwarded, results shown", "q=cats+and+dogs" in calls[0] and "Found it" in r.html and r.title == "Search: cats and dogs", r.title)
check("search: no sort links on search results", "sort: " not in r.html)
r, calls = run([("/r/python/search.json", (SEARCH, 200, None))], "https://www.reddit.com/r/python/search/?q=x&restrict_sr=1")
check("search within a subreddit", "restrict_sr=1" in calls[0] and "in r/python" in r.title, r.title)
r, _ = run([("/user/alice/overview.json", (USER, 200, None))], "https://www.reddit.com/user/alice")
check("user page: posts and comments", "Their post" in r.html and "Their comment" in r.html and "Some thread" in r.html and r.title == "u/alice")

# ===================================================================== when Reddit says no
r, calls = run([("www.reddit.com/r/python", ("{}", 200, "https://www.reddit.com/login/?reason=lor2")), ("old.reddit.com/r/python", ("{}", 200, "https://old.reddit.com/login/?reason=lor2"))], "https://www.reddit.com/r/python")
check("login redirect: explained, every way tried", len(calls) == 3 and "login page" in r.html and "give this page" in r.html, calls)
check("login redirect: offers the real page", "?tui=full" in r.html)
r, calls = run([("www.reddit.com/r/python", ("{}", 429, None)), ("old.reddit.com/r/python", ("{}", 429, None))], "https://www.reddit.com/r/python")
check("429: says too many requests", "HTTP 429" in r.html and "Wait a minute" in r.html)
r, _ = run([("/r/secret", ('{"reason": "private", "message": "Forbidden", "error": 403}', 403, None))], "https://www.reddit.com/r/secret")
check("private community: says so", "private" in r.html and "not signed in" in r.html)
r, _ = run([("/r/nope", ("{}", 404, None))], "https://www.reddit.com/r/nope")
check("404: says so", "HTTP 404" in r.html)
r, _ = run([("/r/python", ("<html>blocked</html>", 200, None))], "https://www.reddit.com/r/python")
check("a web page instead of data: says so", "web page instead of data" in r.html)
r, calls = run([("www.reddit.com/r/python", ("{}", 403, None)), ("old.reddit.com/r/python", (LISTING, 200, None))], "https://www.reddit.com/r/python")
check("falls back to old.reddit.com when www refuses twice", len(calls) == 3 and "old.reddit.com" in calls[2] and "A link post" in r.html, calls)
r, _ = run([], "https://www.reddit.com/r/python")
check("network failure: readable message", "Could not reach Reddit" in r.html)

# ===================================================================== getting past a refusal
r, calls = run([("/r/python", (LISTING, 200, None))], "https://www.reddit.com/r/python")
ua, kind = SEEN[0][1].get("User-Agent", ""), SEEN[0][2]
check("the first try says who it is (no pretending to be Firefox)", ua == reddit.APP_UA and "Firefox" not in ua and kind == "xhr", (ua, kind))
check("...and asks for JSON", SEEN[0][1].get("Accept") == "application/json")
only_nav = lambda u, h, k: k == "document"
r, calls = run([(only_nav, (LISTING, 200, None)), ("/r/python", ("{}", 403, None))], "https://www.reddit.com/r/python")
check("refused as an app but allowed as a browser: the second try works", len(calls) == 2 and "A link post" in r.html and SEEN[1][2] == "document", [c[2] for c in SEEN])
block_page = "<html><body><h1>Whoa there, pardner!</h1><p>Your request has been blocked due to a network policy. Try logging in.</p><script>x()</script></body></html>"
r, calls = run([("reddit.com", (block_page, 403, None))], "https://www.reddit.com/r/python")
check("all refused: says the network/program was blocked", "blocked this network or program" in r.html)
check("all refused: lists each try", "Tried:" in r.html and r.html.count("HTTP 403") >= 3 and "old.reddit.com: HTTP 403" in r.html, r.html[-900:])
check("all refused: shows what Reddit said (without its markup)", "Reddit said: Whoa there, pardner!" in r.html and "x()" not in r.html and "<h1>Whoa" not in r.html)
check("all refused: says what can help", "What can help" in r.html and "TUIBROWSER_REDDIT_MIRROR" in r.html)
check("all refused: the page text is readable in the terminal", "Tried:" in text_of(r.html) and "REDDIT DIDN'T GIVE THIS PAGE" in text_of(r.html).upper())
# the system curl as a last way
reddit._curl_json = lambda url, ua: (200, "https://www.reddit.com/r/python/.json", json.dumps(LISTING))
r, calls = run([("reddit.com", ("{}", 403, None))], "https://www.reddit.com/r/python")
check("curl rescues a refused request", "A link post" in r.html and len(calls) == 3, calls)
reddit._curl_json = lambda url, ua: (403, url, "{}")
r, _ = run([("reddit.com", ("{}", 403, None))], "https://www.reddit.com/r/python")
check("curl's refusal is on the record too", "curl: HTTP 403" in r.html, r.html[-500:])
reddit._curl_json = lambda *a, **k: None
# the real curl against a real (local) server
import http.server, socketserver, threading, shutil
class Srv(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        self.seen_ua = self.headers.get("User-Agent")
        body = json.dumps({"ua": self.headers.get("User-Agent"), "ok": True}).encode() if self.path.startswith("/good") else b"nope"
        self.send_response(200 if self.path.startswith("/good") else 403); self.end_headers(); self.wfile.write(body)
    def log_message(self, *a): pass
srv = socketserver.TCPServer(("127.0.0.1", 0), Srv); threading.Thread(target=srv.serve_forever, daemon=True).start()
port = srv.server_address[1]
if shutil.which("curl"):
    status, final, text = REAL_CURL(f"http://127.0.0.1:{port}/good.json", "MyUA/1")
    check("real curl: status, final address and body", status == 200 and final.endswith("/good.json") and json.loads(text)["ua"] == "MyUA/1", (status, final, text))
    status, final, text = REAL_CURL(f"http://127.0.0.1:{port}/bad.json", "MyUA/1")
    check("real curl: a refusal comes back as a refusal", status == 403 and text == "nope", (status, text))
    check("real curl: no server at all is None", REAL_CURL("http://127.0.0.1:1/x", "u") is None)
else:
    print("SKIP real curl tests (no curl)")
srv.shutdown()
check("a snippet drops markup and scripts", reddit._snippet("<style>a{}</style><b>Hi</b>  <script>bad()</script> there &amp; back") == "Hi there & back")
# a mirror
os.environ["TUIBROWSER_REDDIT_MIRROR"] = "https://redlib.example/"
r, calls = run([], "https://www.reddit.com/r/python/comments/abc/hello/?sort=top")
check("mirror: Reddit addresses open there (no request to Reddit)", r.redirect == "https://redlib.example/r/python/comments/abc/hello/?sort=top" and calls == [], getattr(r, "redirect", None))
del os.environ["TUIBROWSER_REDDIT_MIRROR"]
# pages that are a JavaScript app
r, calls = run([], "https://www.reddit.com/login/")
check("login page: explained, nothing is fetched", calls == [] and "isn't possible here" in r.html and "JavaScript app" in r.html, calls)
r, calls = run([], "https://old.reddit.com/settings/")
check("settings page: explained too", calls == [] and "Signing in" in r.html)

# ===================================================================== left alone / switched off
r, calls = run([], "https://www.reddit.com/r/python?tui=full")
check("?tui=full goes to the ordinary loader (no JSON request)", not any(".json" in c for c in calls), calls)
r, calls = run([], "https://www.reddit.com/user")
check("unrouted addresses are left to the ordinary loader", not any(".json" in c for c in calls), calls)
os.environ["TUIBROWSER_REDDIT"] = "0"
r, calls = run([], "https://www.reddit.com/r/python")
check("TUIBROWSER_REDDIT=0 turns it off", not any(".json" in c for c in calls), calls)
del os.environ["TUIBROWSER_REDDIT"]
r, _ = run([], "https://redd.it/abc123")
check("redd.it short link", r.redirect == "https://www.reddit.com/comments/abc123/", getattr(r, "redirect", None))
# small helpers
check("_age", reddit._age(NOW - 30, NOW) == "just now" and reddit._age(NOW - 7200, NOW) == "2h ago" and reddit._age(NOW - 86400 * 40, NOW) == "1mo ago" and reddit._age(None) == "")
check("_num", reddit._num(5) == "5" and reddit._num(1234) == "1.2k" and reddit._num(15000) == "15k" and reddit._num(2500000) == "2.5M" and reddit._num("x") == "?")
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
