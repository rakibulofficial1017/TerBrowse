"""Checks the Wikipedia adapter and the renderer fix for attributes named parent / children / self (no network needed).
   Run:  python test_wikipedia.py"""
import json, os, sys, tempfile, urllib.parse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, wikipedia

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{extra}]" if extra and not cond else ""))

def text_of(html, cols=100):
    helper.STYLES.clear(); helper.set_viewport(cols, 40)
    return "\n".join(helper.visible(l).rstrip() for l in str(helper.parse_html_to_terminal(html)).split("\n"))

# ===================================================================== renderer: attributes named like constructor arguments
for name, frag in {"parent": '<div parent="x">hello</div>', "children": '<div children="x">hello</div>', "self": '<a self="1" href="/z">hello</a>',
                   "unknown tag": '<foo-bar parent="p" children="c" self="s">hello</foo-bar>', "all three": '<p parent=a children=b self=c class=k>hello</p>'}.items():
    try:
        t = text_of(f"<html><body>{frag}</body></html>")
        check(f"attribute '{name}' no longer crashes the page", "hello" in t, t)
    except Exception as exc:
        check(f"attribute '{name}' no longer crashes the page", False, exc)
el = helper.parse_html_to_terminal('<html><body><div id="d" parent="p1" children="c1">hi</div></body></html>')
d = next(n for n in el.walk() if n.attributes.get("id") == "d")
check("the attribute is kept as an ordinary attribute", d.attributes.get("parent") == "p1" and d.attributes.get("children") == "c1")
c = d.cloneNode(True)
check("cloneNode keeps it too", c.attributes.get("parent") == "p1" and c.attributes.get("children") == "c1")

# ===================================================================== tidying an article
try:
    from wiki_sample import SAMPLE, PARSE
except ImportError:
    SAMPLE = PARSE = None
if SAMPLE is None:
    print("SKIP tidy tests (sample missing)")
else:
    desc, cleaned = wikipedia.tidy_article(SAMPLE)
    check("short description extracted", desc == "Capital and largest city of France", desc)
    for what, needle in (("citation markers", "cite_ref"), ("edit links", "editsection"), ("navbox", "navbox"), ("authority control", "Authority control"),
                         ("style blocks", "<style"), ("tiny flag icons", "Flag.svg"), ("hidden description", "shortdescription"),
                         ("citation back-links", "mw-cite-backlink"), ("math fallback image", "media/math"), ("red-link href", "redlink")):
        check(f"removed: {what}", needle not in cleaned, needle)
    check("math became plain text", "<code>E=mc^{2}</code>" in cleaned, cleaned[cleaned.find("area is given"):][:120])
    check("big image kept, scheme-relative src fixed", 'src="https://upload.wikimedia.org/wikipedia/commons/thumb/a/a/Paris.jpg/250px-Paris.jpg"' in cleaned)
    check("ordinary link kept", '<a href="/wiki/France"' in cleaned)
    check("no empty link left where an icon was", '<a href="/wiki/France"></a>' not in cleaned)
    check("infobox comes after the first paragraph", cleaned.index("<b>Paris</b>") < cleaned.index('class="infobox') < cleaned.index("Since the 17th century"))
    check("headings keep their ids (for #links)", 'id="History"' in cleaned and 'id="Roman_era"' in cleaned)
    check("data tables are kept", "wikitable" in cleaned and "2,165,423" in cleaned)

# ===================================================================== loading through the router
class Fake:
    def __init__(self, url, body, status=200): self._u, self._b, self.status, self.code = url, body.encode(), status, status; self.headers = {}
    def geturl(self): return self._u
    def read(self, n=-1): return self._b
    def __enter__(self): return self
    def __exit__(self, *a): return False

def run(responses, url):
    calls = []
    with tempfile.TemporaryDirectory() as d:
        loader = router.Loader(router.Profile(d))
        def fake_open(u, method="GET", body=None, headers=None, referer=None, kind="document", timeout=20):
            calls.append(u)
            q = urllib.parse.parse_qs(urllib.parse.urlsplit(u).query)
            for pred, payload in responses:
                if pred(q):
                    if isinstance(payload, Exception): raise payload
                    return Fake(u, json.dumps(payload))
            raise OSError("unexpected request " + u)
        loader._open = fake_open
        return loader.load(url), calls

is_parse = lambda q: q.get("action") == ["parse"]
if PARSE:
    r, calls = run([(is_parse, PARSE)], "https://en.wikipedia.org/wiki/Paris,_France")
    check("article: one API request, nothing else fetched", len(calls) == 1 and "action=parse" in calls[0] and "disableeditsection=1" in calls[0], calls)
    check("article: canonical address after a redirect", r.url == "https://en.wikipedia.org/wiki/Paris", r.url)
    check("article: title, description, redirect note", r.title == "Paris" and "Capital and largest city of France" in r.html and "Redirected from Paris, France" in r.html)
    check("article: contents row links to the sections", 'href="#History"' in r.html and "Contents:" in r.html)
    check("article: search box and random link", 'name="search"' in r.html and "Special:Random" in r.html)
    check("article: link back to the original page", "/wiki/Paris?tui=full" in r.html)
    shown = text_of(r.html)
    check("article: reads cleanly in the terminal", "PARIS" in shown and "[1]" not in shown and "[edit]" not in shown and "navigation junk" not in shown)
    r, _ = run([(is_parse, PARSE)], "https://en.wikipedia.org/wiki/Paris#Geography")
    check("article: #section in the address survives", r.url.endswith("#Geography"), r.url)
    r, _ = run([(is_parse, PARSE)], "https://de.wikipedia.org/wiki/Paris")
    check("other language editions work", r.url.startswith("https://de.wikipedia.org/wiki/") and "https://de.wikipedia.org/w/index.php" in r.html)

r, calls = run([], "https://en.wikipedia.org/wiki/Paris?tui=full")
check("?tui=full is left to the ordinary loader (no API call)", calls == [] or "api.php" not in " ".join(calls), calls)
r, calls = run([], "https://en.m.wikipedia.org/wiki/Paris?x=1")
check("mobile site -> desktop site", r.redirect == "https://en.wikipedia.org/wiki/Paris?x=1", getattr(r, "redirect", None))
r, calls = run([(is_parse, {"error": {"code": "missingtitle", "info": "no"}})], "https://en.wikipedia.org/wiki/Zzzzqx")
check("missing page: says so and offers a search", r.title == "No such page" and "no page with this exact title" in r.html and "fulltext=1" in r.html)
r, calls = run([(is_parse, OSError("offline"))], "https://en.wikipedia.org/wiki/Paris")
check("API unreachable: falls back (no error page of ours)", r is None or "api.php" not in getattr(r, "url", ""), r)

for what, url in (("a File: page", "https://en.wikipedia.org/wiki/File:Paris.jpg"), ("a category", "https://en.wikipedia.org/wiki/Category:Cities"),
                  ("Special:RecentChanges", "https://en.wikipedia.org/wiki/Special:RecentChanges"), ("edit view", "https://en.wikipedia.org/w/index.php?title=Paris&action=edit"),
                  ("an old revision", "https://en.wikipedia.org/w/index.php?title=Paris&oldid=123"), ("history", "https://en.wikipedia.org/w/index.php?title=Paris&action=history")):
    r, calls = run([], url)
    check(f"{what}: left to the ordinary loader", not any("api.php" in c for c in calls), calls)
os.environ["TUIBROWSER_WIKI"] = "0"
r, calls = run([], "https://en.wikipedia.org/wiki/Paris")
check("TUIBROWSER_WIKI=0 switches the adapter off", not any("api.php" in c for c in calls), calls)
del os.environ["TUIBROWSER_WIKI"]
check("index.php?title=Foo is treated as an article", run([(is_parse, PARSE or {"error": {"code": "x"}})], "https://en.wikipedia.org/w/index.php?title=Paris")[1][0].count("page=Paris") == 1)

# ===================================================================== search, random, portal
SEARCH = {"query": {"searchinfo": {"totalhits": 1234, "suggestion": "paris texas"},
                    "search": [{"title": "Paris, Texas", "wordcount": 4500, "snippet": 'The <span class="searchmatch">Paris</span> area <i>x</i> <script>bad()</script>'},
                               {"title": "Paris", "wordcount": 9000, "snippet": 'capital of <span class="searchmatch">France</span>'}]},
          "continue": {"sroffset": 20}}
is_search = lambda q: q.get("list") == ["search"]
r, calls = run([(is_search, SEARCH)], "https://en.wikipedia.org/w/index.php?search=paris+tx&fulltext=1")
check("search: results as links to articles", 'href="https://en.wikipedia.org/wiki/Paris,_Texas"' in r.html and "4,500 words" in r.html)
check("search: match highlighted, other markup stripped", "<b>Paris</b>" in r.html and "<script>" not in r.html and "<i>" not in r.html)
check("search: total, did-you-mean, more-results link", "1,234 results" in r.html and "Did you mean" in r.html and "offset=20" in r.html)
check("search: sends the search term and a page size", "srsearch=paris+tx" in calls[0] and "srlimit=20" in calls[0], calls[0])
check("search page reads cleanly", "SEARCH: PARIS TX" in text_of(r.html) and "2. Paris" in text_of(r.html))
r, _ = run([(is_search, SEARCH)], "https://en.wikipedia.org/w/index.php?search=Paris,+Texas")
check("search for an exact title goes straight to the article", r.redirect == "https://en.wikipedia.org/wiki/Paris,_Texas", getattr(r, "redirect", None))
r, _ = run([(is_search, SEARCH)], "https://en.wikipedia.org/w/index.php?search=Paris,+Texas&fulltext=1")
check("...unless full-text search was asked for", not getattr(r, "redirect", None) and "Search:" in r.html)
r, _ = run([(is_search, {"query": {"search": []}})], "https://en.wikipedia.org/w/index.php?search=qqqq&fulltext=1")
check("search with no results says so", "Nothing found" in r.html)
r, _ = run([(lambda q: q.get("list") == ["random"], {"query": {"random": [{"title": "Some Article"}]}})], "https://en.wikipedia.org/wiki/Special:Random")
check("Special:Random picks an article", r.redirect == "https://en.wikipedia.org/wiki/Some_Article", getattr(r, "redirect", None))
r, calls = run([], "https://www.wikipedia.org/")
check("portal page: search box and languages, no request", calls == [] and 'name="search"' in r.html and "Deutsch" in r.html)

# a non-Wikipedia site is untouched
import sites
check("other sites are not touched", sites.load(None, "https://example.com/wiki/Paris") is None)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
