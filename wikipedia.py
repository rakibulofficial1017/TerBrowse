"""Wikipedia, made for reading in a terminal (used by sites.py).

A normal Wikipedia page drags in a dozen stylesheets and scripts, a sidebar, navigation boxes, [edit] links,
a citation marker after every sentence and hundreds of tiny flag icons. Here the article text comes straight from
Wikipedia's own API (one request) and is tidied:

    - the short description sits under the title; a compact "Contents" row links to each section
    - the infobox moves to just after the first paragraph, so the text starts at the top of the screen
    - removed: navboxes, sidebars, [edit] links, citation markers, "authority control", hidden bits, tiny icons;
      links to pages that don't exist become plain text; formulas become their plain-text form
    - search shows a clean list with "did you mean", Special:Random works, and so does a redirect (shown as such)

Any wiki address with ?tui=full is left alone, so the original page is always one link away ([original page]).
TUIBROWSER_WIKI=0 turns this adapter off.
"""
import html as _html
import json
import os
import re
import urllib.parse
from html.parser import HTMLParser

HOST_RE = re.compile(r"^(?P<lang>[a-z]{2,3}(?:-[a-z]+)?|simple)(?P<mobile>\.m)?\.wikipedia\.org$")
SKIP_NAMESPACES = {"special", "file", "media", "category", "image"}       # left to the ordinary page loader
UA_HEADERS = {"Accept": "application/json"}
SEARCH_PAGE = 20

CSS = """<style>
html { color: #e6e6e6; }
h1 { color: cyan; } h2 { color: gold; } h3 { color: lightblue; } h4 { color: lightgreen; } h5 { color: lightgreen; } h6 { color: lightgreen; }
a { color: #7fb4ff; }
.dim { color: gray; } .bad { color: red; font-weight: bold; } .tag { color: orange; }
.hatnote { color: gray; font-style: italic; }
.infobox { border: 1px solid gray; }
.infobox-above, .infobox-title { color: cyan; font-weight: bold; }
.infobox-label, .infobox-header { color: gold; }
.infobox-image, .infobox-caption { color: gray; }
.thumbcaption, figcaption { color: gray; }
.wikitable { border: 1px solid gray; } .wikitable th { color: gold; }
input { color: white; background: #3b4261; width: 40; } button { color: black; background: lightgreen; font-weight: bold; }
</style>"""

# classes whose elements (and everything inside) are dropped
DROP_CLASSES = {
    "navbox", "navbox-inner", "navbox-styles", "vertical-navbox", "sidebar", "sistersitebox", "authority-control",
    "mw-editsection", "mw-editsection-like", "noprint", "mw-empty-elt", "shortdescription", "metadata", "ambox",
    "mw-cite-backlink", "mw-jump-link", "toc", "toccolours-empty", "portalbox", "side-box", "navbar", "mw-authority-control",
    "printfooter", "catlinks", "refbegin-hanging-indents-hidden", "mw-collapsible-toggle", "mbox-small",
}
DROP_TAGS = {"style", "script", "link", "meta", "noscript", "form", "button", "input", "select", "textarea", "iframe", "object"}
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}
KEEP_ATTRS = {"href", "src", "alt", "id", "class", "colspan", "rowspan", "start", "scope", "datetime"}


# ---------------------------------------------------------------------------------------------- a small HTML tree
class Node:
    __slots__ = ("tag", "attrs", "kids", "parent")

    def __init__(self, tag, attrs=None, parent=None):
        self.tag, self.attrs, self.kids, self.parent = tag, attrs or {}, [], parent

    def classes(self):
        return set((self.attrs.get("class") or "").split())

    def has(self, cls):
        return cls in self.classes()

    def text(self):
        return "".join(k if isinstance(k, str) else k.text() for k in self.kids)

    def walk(self):
        for k in self.kids:
            if isinstance(k, Node):
                yield k
                yield from k.walk()

    def detach(self):
        if self.parent is not None:
            self.parent.kids = [k for k in self.parent.kids if k is not self]
            self.parent = None


class _Builder(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = self.cur = Node("#root")

    def _add(self, tag, attrs):
        node = Node(tag, {k: (v if v is not None else "") for k, v in attrs}, self.cur)
        self.cur.kids.append(node)
        return node

    def handle_starttag(self, tag, attrs):
        node = self._add(tag, attrs)
        if tag not in VOID:
            self.cur = node

    def handle_startendtag(self, tag, attrs):
        self._add(tag, attrs)

    def handle_endtag(self, tag):
        node = self.cur
        while node is not self.root and node.tag != tag:
            node = node.parent
        if node is not self.root:
            self.cur = node.parent

    def handle_data(self, data):
        self.cur.kids.append(data)


def parse_tree(html):
    builder = _Builder()
    builder.feed(html)
    builder.close()
    return builder.root


def _img_width(node):
    try:
        return int(node.attrs.get("width", ""))
    except ValueError:
        return None


def _math_text(node):
    """The plain-text form of a formula element, or None."""
    for n in [node] + list(node.walk()):
        alt = n.attrs.get("alttext") or (n.attrs.get("alt") if n.tag == "img" else "")
        if alt:
            alt = re.sub(r"^\{\\displaystyle\s*(.*?)\}$", r"\1", alt.strip(), flags=re.S)
            return re.sub(r"\s+", " ", alt)
    return None


def clean(node):
    """Drop what a terminal reader doesn't want, in place."""
    for kid in list(node.kids):
        if not isinstance(kid, Node):
            continue
        cls = kid.classes()
        style = (kid.attrs.get("style") or "").replace(" ", "").lower()
        if (kid.tag in DROP_TAGS or cls & DROP_CLASSES or "display:none" in style
                or (kid.tag == "sup" and "reference" in cls)
                or (kid.tag == "img" and (_img_width(kid) or 999) < 60)
                or (kid.tag == "table" and "sidebar" in cls)
                or kid.attrs.get("role") == "navigation"):
            node.kids.remove(kid)
            continue
        if "mwe-math-element" in cls or kid.tag == "math":
            text = _math_text(kid)
            node.kids[node.kids.index(kid)] = _text_node(text) if text else ""
            continue
        if kid.tag == "a" and "new" in cls:                        # a red link: that page doesn't exist
            kid.tag, kid.attrs = "span", {}
        clean(kid)
        if kid.tag in ("a", "span") and not kid.text().strip() and not any(isinstance(n, Node) and n.tag in ("img", "br", "table") for n in kid.walk()):
            node.kids.remove(kid)                                  # what was inside (an icon) is gone: don't leave an empty link


def _text_node(text):
    n = Node("code")
    n.kids.append(text)
    return n


def serialize(node):
    out = []
    for kid in node.kids:
        if isinstance(kid, str):
            out.append(_html.escape(kid, quote=False))
            continue
        attrs = ""
        for k, v in kid.attrs.items():
            if k not in KEEP_ATTRS:
                continue
            if k == "src" and v.startswith("//"):
                v = "https:" + v
            attrs += f' {k}="{_html.escape(v, quote=True)}"'
        if kid.tag in VOID:
            out.append(f"<{kid.tag}{attrs}>")
        else:
            out.append(f"<{kid.tag}{attrs}>{serialize(kid)}</{kid.tag}>")
    return "".join(out)


def _short_description(root):
    for n in root.walk():
        if n.has("shortdescription"):
            return re.sub(r"\s+", " ", n.text()).strip()
    return ""


def _move_infobox(body):
    """Put the infobox after the first real paragraph instead of before the whole article."""
    boxes = []
    for n in body.walk():
        if n.tag in ("h2", "h3"):
            break
        if n.tag == "table" and n.has("infobox"):
            boxes.append(n)
    if not boxes:
        return
    top = [k for k in body.kids if isinstance(k, Node)]
    anchor = next((k for k in top if k.tag == "p" and len(k.text().strip()) >= 40), None)
    for b in boxes:
        b.detach()
    if anchor is None:
        return
    at = body.kids.index(anchor) + 1
    body.kids[at:at] = boxes


def tidy_article(html):
    """(short description, cleaned HTML) for the HTML of an article body."""
    root = parse_tree(html)
    desc = _short_description(root)
    clean(root)
    body = next((n for n in root.walk() if n.has("mw-parser-output")), root)
    _move_infobox(body)
    return desc, serialize(body)


# ---------------------------------------------------------------------------------------------- pages
def _e(text):
    return _html.escape(str(text or ""), quote=True)


def _article_url(host, title, fragment=""):
    path = urllib.parse.quote(str(title).replace(" ", "_"), safe="/:()!$&'*+,;=@~-._")
    return f"https://{host}/wiki/{path}" + (("#" + urllib.parse.quote(fragment.replace(" ", "_"), safe="")) if fragment else "")


def _header(host, query=""):
    return (f'<form action="https://{host}/w/index.php" method="get"><a href="https://{host}/wiki/Main_Page">Wikipedia</a> '
            f'<input name="search" value="{_e(query)}" placeholder="Search Wikipedia"> <button>Search</button> '
            f'<a href="https://{host}/wiki/Special:Random">[random]</a></form><hr>')


def _page(title, body):
    return f"<!DOCTYPE html><html><head><title>{_e(title)}</title>{CSS}</head><body>{body}</body></html>"


def _api(loader, host, **params):
    """(data, '') from the wiki's API, or (None, why)."""
    query = urllib.parse.urlencode(dict(params, format="json", formatversion="2"))
    try:
        resp = loader._open(f"https://{host}/w/api.php?{query}", "GET", None, UA_HEADERS, None, "xhr", timeout=20)
        with resp:
            raw = loader._read(resp)
        data = json.loads(raw.decode("utf-8", "replace") if isinstance(raw, (bytes, bytearray)) else raw)
    except Exception as exc:
        return None, str(exc)
    if isinstance(data, dict) and data.get("error"):
        return data, ""
    return data, ""


def _contents(sections):
    top = [s for s in sections if str(s.get("toclevel")) == "1" and s.get("anchor")]
    if len(top) < 3:
        return ""
    links = " | ".join(f'<a href="#{_e(s["anchor"])}">{_e(re.sub(r"<[^>]+>", "", str(s.get("line", ""))))}</a>' for s in top)
    return f'<p class="dim">Contents: {links}</p>'


def render_article(host, requested, parse):
    title = parse.get("title") or requested
    desc, body = tidy_article(parse.get("text") or "")
    note = ""
    redirects = parse.get("redirects") or []
    if redirects and redirects[0].get("from"):
        note = f'<p class="dim">(Redirected from {_e(redirects[0]["from"])})</p>'
    page = (_header(host) + f"<h1>{_e(title)}</h1>" + (f'<p class="dim">{_e(desc)}</p>' if desc else "") + note
            + _contents(parse.get("sections") or []) + f'<div class="wiki">{body}</div><hr>'
            f'<p class="dim">From Wikipedia, the free encyclopedia (CC BY-SA). '
            f'<a href="{_e(_article_url(host, title))}?tui=full">[original page]</a></p>')
    fragment = (redirects[0].get("tofragment") or "") if redirects else ""
    return title, _page(title + " - Wikipedia", page), _article_url(host, title, fragment)


def render_search(host, term, data, offset):
    q = data.get("query") or {}
    results = q.get("search") or []
    info = q.get("searchinfo") or {}
    out = _header(host, term) + f'<h1>Search: {_e(term)}</h1>'
    if info.get("totalhits") is not None:
        out += f'<p class="dim">{int(info["totalhits"]):,} results</p>'
    if info.get("suggestion"):
        link = f"https://{host}/w/index.php?search={urllib.parse.quote_plus(info['suggestion'])}&fulltext=1"
        out += f'<p>Did you mean <a href="{_e(link)}">{_e(info.get("suggestion"))}</a>?</p>'
    if not results:
        out += f'<p class="bad">Nothing found for {_e(term)}.</p>'
    items = []
    for r in results:
        snippet = re.sub(r"<span class=\"searchmatch\">(.*?)</span>", r"<b>\1</b>", str(r.get("snippet") or ""), flags=re.S)
        snippet = re.sub(r"<(?!/?b>)[^>]+>", "", snippet)
        words = f' <span class="dim">({int(r["wordcount"]):,} words)</span>' if r.get("wordcount") else ""
        items.append(f'<li><a href="{_e(_article_url(host, r.get("title", "")))}">{_e(r.get("title", ""))}</a>{words}<br>{snippet}</li>')
    if items:
        out += "<ol start=\"%d\">%s</ol>" % (offset + 1, "".join(items))
    nxt = (data.get("continue") or {}).get("sroffset")
    if nxt:
        link = f"https://{host}/w/index.php?search={urllib.parse.quote_plus(term)}&fulltext=1&offset={nxt}"
        out += f'<p><a href="{_e(link)}">More results</a></p>'
    return f"Search: {term}", _page(f"Search: {term}", out)


def _portal(url):
    langs = (("en", "English"), ("simple", "Simple English"), ("de", "Deutsch"), ("fr", "Français"), ("es", "Español"),
             ("ja", "日本語"), ("ru", "Русский"), ("it", "Italiano"), ("zh", "中文"), ("pt", "Português"), ("ar", "العربية"))
    links = " | ".join(f'<a href="https://{c}.wikipedia.org/wiki/Main_Page">{_e(n)}</a>' for c, n in langs)
    body = ('<h1>Wikipedia</h1><p class="dim">The free encyclopedia</p>'
            '<form action="https://en.wikipedia.org/w/index.php" method="get"><input name="search" placeholder="Search Wikipedia"> <button>Search</button></form>'
            f"<p>{links}</p>")
    return "Wikipedia", _page("Wikipedia", body)


# ---------------------------------------------------------------------------------------------- entry point
def load(loader, url):
    """A router.Resource for a Wikipedia address, or None to leave it to the ordinary loader."""
    if os.environ.get("TUIBROWSER_WIKI", "1") == "0":
        return None
    import router
    parts = urllib.parse.urlsplit(url)
    host = (parts.hostname or "").lower()
    if host in ("wikipedia.org", "www.wikipedia.org") and parts.path.strip("/") == "":
        title, html = _portal(url)
        return router.Resource(url, html, title)
    m = HOST_RE.match(host)
    if not m:
        return None
    query = urllib.parse.parse_qs(parts.query)
    if "tui" in query:                                                       # [original page]
        return None
    if m.group("mobile"):                                                    # en.m.wikipedia.org -> en.wikipedia.org
        return router.Resource(url, redirect=urllib.parse.urlunsplit(("https", host.replace(".m.", ".", 1), parts.path, parts.query, parts.fragment)))
    path = parts.path
    page = None
    if path.startswith("/wiki/"):
        page = urllib.parse.unquote(path[len("/wiki/"):])
    elif path in ("/w/index.php", "/index.php"):
        page = (query.get("title") or [None])[0]
        if (query.get("action") or ["view"])[0] != "view" or any(k in query for k in ("oldid", "diff", "veaction", "printable")):
            return None                                                      # edit, history, an old revision...: the real page
    else:
        return None
    # search (index.php?search=, Special:Search)
    search = (query.get("search") or [None])[0]
    namespace = page.split(":", 1)[0].strip().lower() if page and ":" in page else ""
    if search is not None or namespace == "special" and page.split(":", 1)[1].lower().startswith("search"):
        term = (search if search is not None else (query.get("q") or [""])[0]).strip()
        if not term:
            return None
        try:
            offset = int((query.get("offset") or ["0"])[0])
        except ValueError:
            offset = 0
        data, why = _api(loader, host, action="query", list="search", srsearch=term, srlimit=SEARCH_PAGE, sroffset=offset,
                         srprop="snippet|wordcount", srinfo="totalhits|suggestion")
        if not data or data.get("error"):
            return None
        first = ((data.get("query") or {}).get("search") or [{}])[0].get("title", "")
        if first and "fulltext" not in query and offset == 0 and first.casefold() == term.casefold():
            return router.Resource(url, redirect=_article_url(host, first))      # an exact title: go straight to it
        title, html = render_search(host, term, data, offset)
        return router.Resource(url, html, title)
    if namespace == "special" and page.split(":", 1)[1].lower() == "random":
        data, why = _api(loader, host, action="query", list="random", rnnamespace=0, rnlimit=1)
        picked = ((data or {}).get("query") or {}).get("random") or []
        return router.Resource(url, redirect=_article_url(host, picked[0]["title"])) if picked else None
    if not page or namespace in SKIP_NAMESPACES:
        return None
    data, why = _api(loader, host, action="parse", page=page, prop="text|sections|displaytitle", redirects=1,
                     disableeditsection=1, disablelimitreport=1, disabletoc=1, wrapoutputclass="mw-parser-output")
    if data is None:
        return None                                                          # can't reach the API: the ordinary page may still work
    if data.get("error"):
        if data["error"].get("code") == "missingtitle":
            link = f"https://{host}/w/index.php?search={urllib.parse.quote_plus(page.replace('_', ' '))}&fulltext=1"
            body = (_header(host) + f'<h1>{_e(page.replace("_", " "))}</h1><p class="bad">Wikipedia has no page with this exact title.</p>'
                    f'<p><a href="{_e(link)}">Search for it</a></p>')
            return router.Resource(url, _page("No such page", body), "No such page")
        return None
    parse = data.get("parse")
    if not parse or not parse.get("text"):
        return None
    title, html, final = render_article(host, page.replace("_", " "), parse)
    if parts.fragment and "#" not in final:
        final += "#" + parts.fragment
    return router.Resource(final, html, title)
