"""Reddit, made for reading in a terminal (used by sites.py).

Reddit's own pages are a large JavaScript app (and send visitors without a login to a login page), so nothing useful can
be drawn from them here. Reddit also publishes the same content as JSON, by adding .json to an address: that is read here
and shown as plain pages.

    reddit.com/                         the front page             /r/NAME, /r/NAME/new, /r/NAME/top?t=week ...
    /r/NAME/comments/ID/slug/           a thread with its comments (nested, sortable)
    /user/NAME                          a person's posts and comments
    /search?q=...  /r/NAME/search?q=    search

When Reddit refuses (it does that to some networks, and when asked too often) the page says why, with the status it sent.
Addresses with ?tui=full are left to the ordinary loader. TUIBROWSER_REDDIT=0 turns this adapter off.
"""
import html as _html
import json
import os
import re
import shutil
import subprocess
import time
import urllib.parse

HOSTS = {"reddit.com", "www.reddit.com", "old.reddit.com", "new.reddit.com", "m.reddit.com", "np.reddit.com", "i.reddit.com",
         "amp.reddit.com", "sh.reddit.com"}
SORTS = ("hot", "new", "top", "rising", "controversial", "best")
COMMENT_SORTS = ("best", "top", "new", "controversial", "old", "qa")
PASS_PARAMS = ("t", "sort", "after", "before", "count", "limit", "q", "restrict_sr", "type", "include_over_18")
MAX_COMMENTS = 300
MAX_DEPTH = 8
BASE = "https://www.reddit.com"

CSS = """<style>
html { color: #e6e6e6; }
h1 { color: cyan; } h2 { color: gold; } h3 { color: lightblue; }
a { color: #7fb4ff; }
.dim { color: gray; } .bad { color: red; font-weight: bold; } .tag { color: orange; } .up { color: #ff8c5a; } .mod { color: lightgreen; }
blockquote { color: gray; }
input { color: white; background: #3b4261; width: 40; } button { color: black; background: lightgreen; font-weight: bold; }
</style>"""


def _e(text):
    return _html.escape(str(text if text is not None else ""), quote=True)


def _page(title, body):
    return f"<!DOCTYPE html><html><head><title>{_e(title)}</title>{CSS}</head><body>{body}</body></html>"


def _num(n):
    try:
        n = int(n)
    except (TypeError, ValueError):
        return "?"
    if abs(n) >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if abs(n) >= 10_000:
        return f"{n / 1000:.0f}k"
    if abs(n) >= 1000:
        return f"{n / 1000:.1f}k"
    return str(n)


def _age(stamp, now=None):
    try:
        secs = int((now if now is not None else time.time()) - float(stamp))
    except (TypeError, ValueError):
        return ""
    for size, unit in ((31536000, "y"), (2592000, "mo"), (86400, "d"), (3600, "h"), (60, "m")):
        if secs >= size:
            return f"{secs // size}{unit} ago"
    return "just now"


def _safe_html(markup):
    """Reddit's own (already sanitised) HTML for a post or comment, run through the same tidying as Wikipedia's."""
    import wikipedia
    root = wikipedia.parse_tree(markup or "")
    wikipedia.clean(root)
    return wikipedia.serialize(root)


# ---------------------------------------------------------------------------------------------- what to ask for
def route(parts):
    """(kind, json path, canonical path) for a reddit.com address, or None. kind: listing | thread | user | search."""
    path = parts.path or "/"
    segs = [s for s in path.split("/") if s]
    if not segs:
        return "listing", "/.json", "/"
    low = [s.lower() for s in segs]
    if low[0] in SORTS and len(segs) == 1:
        return "listing", f"/{low[0]}.json", f"/{low[0]}/"
    if low[0] in ("r", "subreddit") and len(segs) >= 2:
        sub = segs[1]
        if len(segs) >= 4 and low[2] == "comments":
            tail = "/".join(segs[3:])                       # id/slug/commentid
            return "thread", f"/r/{sub}/comments/{tail}.json", f"/r/{sub}/comments/{tail}/"
        if len(segs) == 3 and low[2] in SORTS:
            return "listing", f"/r/{sub}/{low[2]}.json", f"/r/{sub}/{low[2]}/"
        if len(segs) == 3 and low[2] == "search":
            return "search", f"/r/{sub}/search.json", f"/r/{sub}/search/"
        if len(segs) == 2:
            return "listing", f"/r/{sub}/.json", f"/r/{sub}/"
        return None
    if low[0] == "comments" and len(segs) >= 2:
        tail = "/".join(segs[1:])
        return "thread", f"/comments/{tail}.json", f"/comments/{tail}/"
    if low[0] in ("user", "u") and len(segs) >= 2:
        name = segs[1]
        tab = low[2] if len(segs) >= 3 and low[2] in ("submitted", "comments", "overview") else "overview"
        return "user", f"/user/{name}/{tab}.json", f"/user/{name}/" + ("" if tab == "overview" else tab + "/")
    if low[0] == "search" and len(segs) == 1:
        return "search", "/search.json", "/search/"
    return None


def _query(parts, extra=None):
    """The query to forward to Reddit (and to put in 'next page' links)."""
    wanted = urllib.parse.parse_qs(parts.query)
    pairs = [(k, wanted[k][0]) for k in PASS_PARAMS if k in wanted]
    pairs += list((extra or {}).items())
    return pairs


# ---------------------------------------------------------------------------------------------- fetching
# Reddit refuses some clients with HTTP 403. What it objects to differs (an unknown program pretending to be a browser, a
# shared or VPN address, too many requests), so several ways are tried in turn and the first that gets data wins.
APP_UA = "TUIBrowser/1.0 (a terminal web browser; reads public Reddit pages as JSON)"     # Reddit asks API clients to say who they are
NAV_HEADERS = {"Accept": "application/json,text/html;q=0.9,*/*;q=0.8"}


def _snippet(text, limit=240):
    """What a refusal page says, as plain text (so it can be shown, and so the cause can be told)."""
    text = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", text or "")
    text = _html.unescape(re.sub(r"<[^>]+>", " ", text))
    return re.sub(r"\s+", " ", text).strip()[:limit]


def _why(status, final_url, text):
    """A sentence about why Reddit didn't give data."""
    said = _snippet(text, 400)
    if "/login" in (final_url or "") or "reason=lor" in (final_url or ""):
        return "Reddit sent this request to its login page (it does that to visitors it doesn't know)."
    if status == 429:
        return "Reddit says too many requests (HTTP 429). Wait a minute and try again."
    if status in (401, 403):
        reason = ""
        try:
            data = json.loads(text)
            reason = data.get("reason") or ""
        except ValueError:
            pass
        if reason in ("private", "quarantined", "gated", "banned"):
            return f"This community is {reason}: Reddit doesn't show it to visitors who are not signed in."
        if re.search(r"network policy|blocked|whoa there|security|verify|robot|captcha", said, re.I):
            return f"Reddit blocked this network or program (HTTP {status})."
        return f"Reddit refused the request (HTTP {status}): it blocks some networks and programs."
    if status == 404:
        return "Reddit has nothing at this address (HTTP 404)."
    if status and status >= 500:
        return f"Reddit had a problem (HTTP {status}). Try again soon."
    return f"Reddit did not answer with data (HTTP {status})."


class Outcome:
    """What a fetch got: data, or the reason, the record of each try, and what Reddit said."""
    def __init__(self):
        self.data, self.why, self.trail, self.said = None, "", [], ""


def _try(loader, label, host, jpath, pairs, headers, kind, out):
    query = urllib.parse.urlencode([("raw_json", "1")] + pairs)
    url = f"https://{host}{jpath}?{query}"
    try:
        resp = loader._open(url, "GET", None, headers, None, kind, timeout=20)
        with resp:
            status = getattr(resp, "status", None) or resp.code
            final = resp.geturl()
            raw = loader._read(resp)
    except Exception as exc:
        out.trail.append(f"{label}: {str(exc)[:60]}")
        out.why = out.why or f"Could not reach Reddit: {exc}"
        return False
    text = raw.decode("utf-8", "replace") if isinstance(raw, (bytes, bytearray)) else str(raw)
    return _judge(label, status, final, text, out)


def _judge(label, status, final, text, out):
    if status == 200 and "/login" not in (final or ""):
        try:
            out.data = json.loads(text)
            return True
        except ValueError:
            out.trail.append(f"{label}: a web page, not data")
            out.why = out.why or "Reddit answered with a web page instead of data."
            out.said = out.said or _snippet(text)
            return False
    out.trail.append(f"{label}: " + ("login page" if "/login" in (final or "") else f"HTTP {status}"))
    out.why = out.why or _why(status, final, text)
    out.said = out.said or _snippet(text)
    return False


def _curl_json(url, ua):
    """(status, final address, text) from the system curl, or None when there isn't one. Its TLS handshake differs from
    Python's, which is sometimes all a refusal is about."""
    exe = shutil.which("curl")
    if not exe:
        return None
    cmd = [exe, "-sS", "-L", "--max-time", "25", "-A", ua, "-H", "Accept: application/json", "-H", "Accept-Language: en-US,en;q=0.9",
           "-w", "\n%{http_code}\n%{url_effective}", url]
    try:
        done = subprocess.run(cmd, capture_output=True, timeout=35, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.SubprocessError):
        return None
    parts = done.stdout.decode("utf-8", "replace").rsplit("\n", 2)
    if len(parts) != 3 or not parts[1].strip().isdigit():
        return None
    status = int(parts[1])
    return None if status == 0 else (status, parts[2].strip(), parts[0])      # 000: curl got no answer at all


def fetch(loader, jpath, pairs):
    """An Outcome: .data when Reddit gave data, otherwise .why / .trail / .said."""
    out = Outcome()
    ways = (("www.reddit.com", "www.reddit.com", {"User-Agent": APP_UA, "Accept": "application/json"}, "xhr"),
            ("www.reddit.com (as a browser)", "www.reddit.com", NAV_HEADERS, "document"),
            ("old.reddit.com", "old.reddit.com", {"User-Agent": APP_UA, "Accept": "application/json"}, "xhr"))
    for label, host, headers, kind in ways:
        if _try(loader, label, host, jpath, pairs, headers, kind, out):
            return out
    query = urllib.parse.urlencode([("raw_json", "1")] + pairs)
    got = _curl_json(f"https://www.reddit.com{jpath}?{query}", APP_UA)
    if got is not None and _judge("curl", got[0], got[1], got[2], out):
        return out
    return out


# ---------------------------------------------------------------------------------------------- rendering
def _header(query="", sub=None):
    action = f"{BASE}/r/{_e(sub)}/search" if sub else f"{BASE}/search"
    restrict = '<input type="hidden" name="restrict_sr" value="1">' if sub else ""
    return (f'<form action="{action}" method="get"><a href="{BASE}/">Reddit</a> <input name="q" value="{_e(query)}" '
            f'placeholder="Search{" r/" + _e(sub) if sub else " Reddit"}"> {restrict}<button>Search</button></form><hr>')


def _post_line(d, full=False):
    parts = [f'<span class="up">▲ {_num(d.get("score"))}</span>', f'{_num(d.get("num_comments"))} comments']
    if d.get("author"):
        parts.append(f"u/{_e(d['author'])}")
    if d.get("subreddit"):
        parts.append(f'<a href="{BASE}/r/{_e(d["subreddit"])}/">r/{_e(d["subreddit"])}</a>')
    age = _age(d.get("created_utc"))
    if age:
        parts.append(age)
    if d.get("domain") and not str(d["domain"]).startswith("self."):
        parts.append(_e(d["domain"]))
    return '<p class="dim">' + " · ".join(parts) + "</p>"


def _tags(d):
    out = ""
    if d.get("stickied"):
        out += ' <span class="mod">[pinned]</span>'
    if d.get("over_18"):
        out += ' <span class="tag">[NSFW]</span>'
    if d.get("spoiler"):
        out += ' <span class="tag">[spoiler]</span>'
    if d.get("link_flair_text"):
        out += f' <span class="tag">[{_e(d["link_flair_text"])}]</span>'
    if d.get("locked"):
        out += ' <span class="dim">[locked]</span>'
    return out


def _permalink(d):
    return BASE + (d.get("permalink") or "")


def _children(listing):
    return ((listing or {}).get("data") or {}).get("children") or [] if isinstance(listing, dict) else []


def _root(canon):
    """/r/python/new/ -> /r/python/ ; /top/ -> / (the address without its sort)."""
    segs = [x for x in canon.split("/") if x]
    if segs and segs[-1] in SORTS:
        segs = segs[:-1]
    return "/" + "/".join(segs) + ("/" if segs else "")


def render_listing(title, canon, query_pairs, data, sub=None, search_q="", kind="listing"):
    items = []
    for child in _children(data):
        k, d = child.get("kind"), child.get("data") or {}
        if k == "t3":
            link = ""
            if d.get("url") and not d.get("is_self") and not str(d["url"]).startswith("/r/") and d["url"] != _permalink(d):
                link = f'<p><a href="{_e(d["url"])}">{_e(d["url"][:90])}</a></p>'
            text = ""
            if d.get("selftext"):
                snip = re.sub(r"\s+", " ", d["selftext"]).strip()
                text = f"<p>{_e(snip[:280])}{'…' if len(snip) > 280 else ''}</p>"
            items.append(f'<li><h3><a href="{_e(_permalink(d))}">{_e(d.get("title"))}</a>{_tags(d)}</h3>{_post_line(d)}{link}{text}</li>')
        elif k == "t1":
            items.append(f'<li><p class="dim">comment on <a href="{_e(_permalink(d))}">{_e(d.get("link_title") or "a post")}</a> in '
                         f'r/{_e(d.get("subreddit"))} · <span class="up">▲ {_num(d.get("score"))}</span> · {_age(d.get("created_utc"))}</p>'
                         f'{_safe_html(d.get("body_html")) or "<p>" + _e(d.get("body")) + "</p>"}</li>')
    pairs = dict(query_pairs)
    out = _header(search_q, sub) + f"<h1>{_e(title)}</h1>"
    if kind == "listing":
        root = _root(canon)
        out += '<p class="dim">sort: ' + " | ".join(f'<a href="{_e(BASE + root + s + "/")}">{s}</a>' for s in ("hot", "new", "top", "rising")) + "</p>"
        if canon.rstrip("/").split("/")[-1] == "top" or pairs.get("t"):
            out += '<p class="dim">time: ' + " | ".join(
                f'<a href="{_e(BASE + _root(canon) + "top/?t=" + t)}">{t}</a>' for t in ("hour", "day", "week", "month", "year", "all")) + "</p>"
    out += "<ol>" + "".join(items) + "</ol>" if items else '<p class="dim">Nothing here.</p>'
    after = ((data or {}).get("data") or {}).get("after") if isinstance(data, dict) else None
    if after:
        more = dict(pairs)
        more["after"] = after
        more["count"] = str(int(pairs.get("count", "0") or 0) + len(items))
        out += f'<p><a href="{_e(BASE + canon + "?" + urllib.parse.urlencode(list(more.items())))}">Next page</a></p>'
    return _page(title, out)


def _comment_tree(children, depth, budget):
    """HTML for a list of comment objects (nested lists); budget[0] counts what is left to show."""
    out, hidden = [], 0
    for child in children:
        kind, d = child.get("kind"), child.get("data") or {}
        if kind == "more":
            hidden += int(d.get("count") or 0)
            continue
        if kind != "t1":
            continue
        if budget[0] <= 0 or depth >= MAX_DEPTH:
            hidden += 1 + _count_replies(d)
            continue
        budget[0] -= 1
        who = f"u/{_e(d.get('author'))}"
        if d.get("is_submitter"):
            who += ' <span class="tag">[OP]</span>'
        if d.get("distinguished") == "moderator":
            who += ' <span class="mod">[mod]</span>'
        if d.get("stickied"):
            who += ' <span class="mod">[pinned]</span>'
        head = f'<p class="dim"><b>{who}</b> · <span class="up">▲ {_num(d.get("score"))}</span> · {_age(d.get("created_utc"))}</p>'
        body = _safe_html(d.get("body_html")) or f"<p>{_e(d.get('body'))}</p>"
        replies = d.get("replies")
        nested = ""
        if isinstance(replies, dict):
            nested = _comment_tree(_children(replies), depth + 1, budget)
        out.append(f"<li>{head}{body}{nested}</li>")
    note = f'<p class="dim">[{hidden} more repl{"y" if hidden == 1 else "ies"} not shown]</p>' if hidden else ""
    return ("<ul>" + "".join(out) + "</ul>" if out else "") + note


def _count_replies(d):
    n = 0
    replies = d.get("replies")
    if isinstance(replies, dict):
        for c in _children(replies):
            if c.get("kind") == "t1":
                n += 1 + _count_replies(c.get("data") or {})
    return n


def render_thread(canon, query_pairs, data):
    if not (isinstance(data, list) and len(data) >= 2):
        return None
    posts = _children(data[0])
    if not posts:
        return None
    d = posts[0].get("data") or {}
    title = d.get("title") or "Reddit thread"
    out = _header("", d.get("subreddit")) + f"<h1>{_e(title)}{_tags(d)}</h1>" + _post_line(d)
    if d.get("selftext_html"):
        out += _safe_html(d["selftext_html"])
    elif d.get("url") and not d.get("is_self") and d["url"] != _permalink(d):
        if re.search(r"\.(jpe?g|png|gif|webp)(\?|$)", d["url"], re.I):
            out += f'<p><img src="{_e(d["url"])}" alt="{_e(title)}"></p>'
        out += f'<p><a href="{_e(d["url"])}">{_e(d["url"][:100])}</a></p>'
    if d.get("is_video") and ((d.get("media") or {}).get("reddit_video") or {}).get("fallback_url"):
        out += f'<p><video src="{_e(d["url"])}" controls></video></p>'
    cur = dict(query_pairs).get("sort", "")
    out += ('<p class="dim">sort comments: ' + " | ".join(
        f'<a href="{_e(BASE + canon + "?sort=" + s)}">{("[" + s + "]") if s == cur else s}</a>' for s in COMMENT_SORTS) + "</p>")
    out += f"<h2>{_num(d.get('num_comments'))} comments</h2>"
    tree = _comment_tree(_children(data[1]), 0, [MAX_COMMENTS])
    out += tree or '<p class="dim">No comments yet.</p>'
    return _page(title, out)


# ---------------------------------------------------------------------------------------------- entry point
def _error_page(url, what, outcome_or_why, canon):
    why = getattr(outcome_or_why, "why", outcome_or_why)
    trail = getattr(outcome_or_why, "trail", [])
    said = getattr(outcome_or_why, "said", "")
    body = _header() + f'<h1>{_e(what)}</h1><p class="bad">{_e(why)}</p>'
    if trail:
        body += f'<p class="dim">Tried: {_e("; ".join(trail))}</p>'
    if said:
        body += f'<p class="dim">Reddit said: {_e(said)}</p>'
    if re.search(r"HTTP (403|429)|blocked|refused|login page", why):
        body += ("<h3>What can help</h3><ul>"
                 "<li>A different network (not a VPN or a work, school or shared connection), or a few minutes' wait if it said too many requests.</li>"
                 "<li>A Reddit viewer you trust (Redlib, for example): set TUIBROWSER_REDDIT_MIRROR=https://its.address and restart. "
                 "Reddit addresses then open there.</li>"
                 "<li>Having curl installed (Windows 10 and 11 have it): it is tried automatically as the last way.</li></ul>")
    body += (f'<p class="dim">Reddit gives its data to this browser through its public JSON addresses. '
             f'<a href="{_e(url.split("?")[0])}?tui=full">Open the page itself</a> (it is a JavaScript app: mostly empty here).</p>')
    return _page(what, body)


NEEDS_THE_APP = ("login", "register", "settings", "message", "submit", "chat", "premium", "coins", "prefs", "notifications", "password", "account")


def _sign_in_page(url):
    body = (_header() + "<h1>Signing in isn't possible here</h1>"
            "<p>Reddit's sign-in page is a JavaScript app that needs a full web browser, so it stays blank in a terminal.</p>"
            '<p class="dim">Reading Reddit does not need an account: subreddits, threads, comments, users and search all work from '
            f'<a href="{BASE}/">the front page</a>. Private and age-gated communities need an account and can\'t be opened here.</p>')
    return _page("Reddit sign-in", body)


def load(loader, url):
    """A router.Resource for a Reddit address, or None to leave it to the ordinary loader."""
    if os.environ.get("TUIBROWSER_REDDIT", "1") == "0":
        return None
    import router
    parts = urllib.parse.urlsplit(url)
    host = (parts.hostname or "").lower()
    if host == "redd.it":
        short = parts.path.strip("/").split("/")[0]
        return router.Resource(url, redirect=f"{BASE}/comments/{short}/") if short else None
    if host not in HOSTS or "tui" in urllib.parse.parse_qs(parts.query):
        return None
    mirror = os.environ.get("TUIBROWSER_REDDIT_MIRROR", "").strip().rstrip("/")
    if mirror and host != urllib.parse.urlsplit(mirror).hostname:
        return router.Resource(url, redirect=mirror + (parts.path or "/") + ("?" + parts.query if parts.query else ""))
    segs0 = [x for x in (parts.path or "/").split("/") if x]
    if segs0 and segs0[0].lower() in NEEDS_THE_APP:
        return router.Resource(BASE + (parts.path or "/"), _sign_in_page(url), "Reddit sign-in")
    found = route(parts)
    if found is None:
        return None
    kind, jpath, canon = found
    pairs = _query(parts, {"limit": "40"} if kind != "thread" else None)
    if kind == "thread" and "limit" not in dict(pairs):
        pairs.append(("limit", "500"))
    got = fetch(loader, jpath, pairs)
    data = got.data
    final_url = BASE + canon + (("?" + urllib.parse.urlencode([p for p in _query(parts) if p[0] != "limit"])) if _query(parts) else "")
    if data is None:
        return router.Resource(final_url, _error_page(url, "Reddit didn't give this page", got, canon), "Reddit")
    if kind == "thread":
        html = render_thread(canon, _query(parts), data)
        if html is None:
            return router.Resource(final_url, _error_page(url, "Reddit didn't give this page", "The answer wasn't a thread.", canon), "Reddit")
        title = re.search(r"<title>(.*?)</title>", html, re.S)
        return router.Resource(final_url, html, _html.unescape(title.group(1)) if title else "Reddit")
    segs = [s for s in canon.split("/") if s]
    if kind == "search":
        q = dict(_query(parts)).get("q", "")
        sub = segs[1] if segs[:1] == ["r"] and len(segs) > 1 else None
        title = f"Search: {q}" + (f" in r/{sub}" if sub else "")
        return router.Resource(final_url, render_listing(title, canon, _query(parts), data, sub=sub, search_q=q, kind="search"), title)
    if kind == "user":
        title = f"u/{segs[1]}" if len(segs) > 1 else "Reddit user"
        return router.Resource(final_url, render_listing(title, canon, _query(parts), data, kind="user"), title)
    sub = segs[1] if segs[:1] == ["r"] and len(segs) > 1 else None
    sort = next((s for s in segs if s in SORTS), "")
    title = (f"r/{sub}" if sub else "Reddit") + (f" - {sort}" if sort else "")
    return router.Resource(final_url, render_listing(title, canon, _query(parts), data, sub=sub), title)
