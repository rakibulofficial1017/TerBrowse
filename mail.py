"""Mail in the browser: Gmail, Outlook, Yahoo, iCloud, Fastmail ... any account with IMAP, as pages at about:mail.

Gmail's own web page is a JavaScript app behind Google's sign-in, which a terminal can't use. Mail programs don't need it:
they speak IMAP (reading) and SMTP (sending), and so does this. Nothing is sent anywhere but your mail provider.

    about:mail                      the inbox (about:mail?f=FOLDER&page=2&q=SEARCH)
    about:mail/message?f=&uid=      one message, with Reply / Forward / Delete / Archive / Spam / star / unread
    about:mail/compose              write a message (also replies and forwards)
    about:mail/folders              every folder / label

Signing in
    Gmail needs an *App Password* (not your normal password): turn on 2-Step Verification, then make one at
    https://myaccount.google.com/apppasswords. Yahoo, iCloud and Outlook want an app password too. Google Workspace
    accounts work unless the administrator turned IMAP off.
    Your password is kept in memory for this session only (never written to disk). To skip the form, set
    TUIBROWSER_MAIL_USER and TUIBROWSER_MAIL_PASSWORD (and TUIBROWSER_MAIL_IMAP / TUIBROWSER_MAIL_SMTP for other servers).

Pictures in mail are not loaded unless you ask (they are how senders see that you opened a message).
"""
import base64
import email
import email.policy
import email.utils
import html as _html
import imaplib
import os
import re
import smtplib
import socket
import ssl
import threading
import time
import urllib.parse
from email.message import EmailMessage

PAGE_SIZE = 25
TIMEOUT = 30
IDLE_CHECK = 25                  # seconds of quiet after which the connection is tested before use
CONNECTION_ERRORS = (imaplib.IMAP4.abort, ConnectionError, ssl.SSLError, socket.timeout, EOFError)

# domain -> (imap host, imap port, smtp host, smtp port, smtp uses SSL from the start, help)
PROVIDERS = {
    "gmail.com": ("imap.gmail.com", 993, "smtp.gmail.com", 465, True,
                  "Gmail needs an App Password: turn on 2-Step Verification, then create one at myaccount.google.com/apppasswords."),
    "googlemail.com": ("imap.gmail.com", 993, "smtp.gmail.com", 465, True, ""),
    "outlook.com": ("outlook.office365.com", 993, "smtp-mail.outlook.com", 587, False,
                    "Microsoft has been switching password sign-in off for many accounts: if it is refused, try an app password."),
    "hotmail.com": ("outlook.office365.com", 993, "smtp-mail.outlook.com", 587, False, ""),
    "live.com": ("outlook.office365.com", 993, "smtp-mail.outlook.com", 587, False, ""),
    "msn.com": ("outlook.office365.com", 993, "smtp-mail.outlook.com", 587, False, ""),
    "yahoo.com": ("imap.mail.yahoo.com", 993, "smtp.mail.yahoo.com", 465, True, "Yahoo needs an app password (Account security > Generate app password)."),
    "ymail.com": ("imap.mail.yahoo.com", 993, "smtp.mail.yahoo.com", 465, True, ""),
    "icloud.com": ("imap.mail.me.com", 993, "smtp.mail.me.com", 587, False, "iCloud needs an app-specific password (appleid.apple.com)."),
    "me.com": ("imap.mail.me.com", 993, "smtp.mail.me.com", 587, False, ""),
    "aol.com": ("imap.aol.com", 993, "smtp.aol.com", 465, True, "AOL needs an app password."),
    "fastmail.com": ("imap.fastmail.com", 993, "smtp.fastmail.com", 465, True, "Fastmail needs an app password (Settings > Privacy & Security)."),
    "zoho.com": ("imap.zoho.com", 993, "smtp.zoho.com", 465, True, ""),
}
ROLE_FLAGS = {"\\sent": "sent", "\\drafts": "drafts", "\\trash": "trash", "\\junk": "spam", "\\archive": "archive", "\\all": "all", "\\flagged": "starred"}
ROLE_NAMES = {"sent": ("sent", "sent items", "sent mail"), "drafts": ("drafts",), "trash": ("trash", "deleted items", "deleted messages", "bin"),
              "spam": ("spam", "junk", "junk e-mail", "junk email", "bulk mail"), "archive": ("archive", "archives")}

CSS = """<style>
html { color: #e6e6e6; }
h1 { color: cyan; } h2 { color: gold; } h3 { color: lightblue; }
a { color: #7fb4ff; }
.dim { color: gray; } .bad { color: red; font-weight: bold; } .good { color: lightgreen; } .tag { color: orange; } .unread { color: white; font-weight: bold; }
blockquote { color: gray; }
input { color: white; background: #3b4261; width: 48; } textarea { color: white; background: #3b4261; }
button { color: black; background: lightgreen; font-weight: bold; }
</style>"""


def _e(text):
    return _html.escape(str(text if text is not None else ""), quote=True)


def _page(title, body):
    return f"<!DOCTYPE html><html><head><title>{_e(title)}</title>{CSS}</head><body>{body}</body></html>"


# ---------------------------------------------------------------------------------------------- IMAP folder names
def utf7_decode(name):
    """IMAP's folder-name encoding ('&AOQ-' for 'ä') to text."""
    def one(m):
        if m.group(1) == "":
            return "&"
        raw = m.group(1).replace(",", "/")
        try:
            return base64.b64decode(raw + "=" * (-len(raw) % 4)).decode("utf-16-be")
        except Exception:
            return m.group(0)
    return re.sub(r"&([^-]*)-", one, name)


class Folder:
    def __init__(self, raw, flags, delim):
        self.raw, self.flags, self.delim = raw, [f.lower() for f in flags], delim
        self.name = utf7_decode(raw)
        self.role = next((ROLE_FLAGS[f] for f in self.flags if f in ROLE_FLAGS), "")
        low = self.name.lower().split("/")[-1].strip()
        if raw.upper() == "INBOX":
            self.role = "inbox"
        elif not self.role:
            self.role = next((r for r, names in ROLE_NAMES.items() if low in names), "")

    @property
    def selectable(self):
        return "\\noselect" not in self.flags and "\\nonexistent" not in self.flags


def parse_list_line(line):
    text = line.decode("utf-8", "replace") if isinstance(line, bytes) else str(line)
    m = re.match(r'^\((?P<flags>[^)]*)\)\s+(?P<delim>"(?:[^"\\]|\\.)*"|NIL)\s+(?P<name>.+)$', text.strip())
    if not m:
        return None
    name = m.group("name").strip()
    if name.startswith('"') and name.endswith('"') and len(name) >= 2:
        name = re.sub(r"\\(.)", r"\1", name[1:-1])
    return Folder(name, m.group("flags").split(), m.group("delim").strip('"'))


def _quote(name):
    return '"' + name.replace("\\", "\\\\").replace('"', '\\"') + '"'


# ---------------------------------------------------------------------------------------------- the account in use
class Session:
    def __init__(self):
        self.lock = threading.RLock()
        self.reset()

    def reset(self):
        self.user = self.password = ""
        self.imap_host, self.imap_port = "", 993
        self.smtp_host, self.smtp_port, self.smtp_ssl = "", 465, True
        self.imap = None
        self.last_used = 0.0
        self.folders = []
        self.flash = ""                  # one line shown on the next page (after a redirect)
        self.flash_bad = False
        self.draft = None
        self.images_ok = False

    @property
    def signed_in(self):
        return bool(self.user and self.password)

    @property
    def is_gmail(self):
        return self.imap_host.endswith("gmail.com") or any(f.raw.startswith("[Gmail]") or f.raw.startswith("[Google Mail]") for f in self.folders)


SESSION = Session()


def say(text, bad=False):
    SESSION.flash, SESSION.flash_bad = text, bad


def _take_flash():
    text, bad = SESSION.flash, SESSION.flash_bad
    SESSION.flash, SESSION.flash_bad = "", False
    return f'<p class="{"bad" if bad else "good"}">{_e(text)}</p>' if text else ""


def provider_for(address):
    domain = address.rsplit("@", 1)[-1].lower().strip()
    return PROVIDERS.get(domain)


def _connect():
    """A logged-in imaplib connection for the session (raises imaplib.IMAP4.error / OSError)."""
    s = SESSION
    conn = imaplib.IMAP4_SSL(s.imap_host, s.imap_port, timeout=TIMEOUT)
    try:
        conn.login(s.user, s.password)
    except Exception:
        try:
            conn.logout()
        except Exception:
            pass
        raise
    return conn


def imap():
    """The session's connection. Used within the last few seconds it is trusted; after a quiet spell it is tested (NOOP) first,
    and a dead one is replaced."""
    s = SESSION
    with s.lock:
        now = time.monotonic()
        if s.imap is not None and now - s.last_used < IDLE_CHECK:
            s.last_used = now
            return s.imap
        if s.imap is not None:
            try:
                s.imap.noop()
                s.last_used = now
                return s.imap
            except Exception:
                s.imap = None
        s.imap = _connect()
        s.last_used = now
        return s.imap


def load_folders(force=False):
    s = SESSION
    if s.folders and not force:
        return s.folders
    typ, data = imap().list()
    folders = []
    for line in data or []:
        if isinstance(line, tuple):
            line = line[0]
        f = parse_list_line(line) if line else None
        if f is not None and f.selectable:
            folders.append(f)
    s.folders = folders
    return folders


def folder_by_role(role):
    return next((f for f in load_folders() if f.role == role), None)


def friendly_error(exc, signing_in=False):
    text = str(exc)
    refused = (isinstance(exc, smtplib.SMTPAuthenticationError)
               or re.search(r"AUTHENTICATIONFAILED|Invalid credentials|authentication failed|LOGIN failed|\[AUTH|Username and Password not accepted", text, re.I)
               or (signing_in and isinstance(exc, imaplib.IMAP4.error)))
    if refused:
        hint = provider_for(SESSION.user)
        extra = (" " + hint[5]) if hint and hint[5] else " If the account has 2-step verification, an app password is needed."
        return "The mail server refused the sign-in (" + text.strip("b'\" ")[:120] + ")." + extra
    if isinstance(exc, TimeoutError) or "timed out" in text:
        return "The mail server didn't answer in time. Check the connection and try again."
    if isinstance(exc, imaplib.IMAP4.error):
        return "The mail server said: " + text.strip("b'\" ")[:160]
    return f"Could not reach the mail server: {text[:160]}"


# ---------------------------------------------------------------------------------------------- reading messages
def _decode_header(msg, name):
    try:
        return str(msg[name] or "").strip()
    except Exception:
        return ""


def _who(value):
    """'Ada Lovelace <ada@x.org>' -> ('Ada Lovelace', 'ada@x.org'); several people -> the first."""
    try:
        name, addr = email.utils.parseaddr(str(value))
    except Exception:
        return str(value), ""
    return (name or addr or str(value)).strip(), addr


def _when(value):
    try:
        dt = email.utils.parsedate_to_datetime(str(value)).astimezone()
    except Exception:
        return str(value)[:16]
    now = time.localtime()
    if (dt.year, dt.month, dt.day) == (now.tm_year, now.tm_mon, now.tm_mday):
        return dt.strftime("%H:%M")
    return dt.strftime("%b %d") if dt.year == now.tm_year else dt.strftime("%Y-%m-%d")


def _fetch_parts(data):
    """(response line, payload) pairs out of an imaplib FETCH answer."""
    return [(item[0].decode("utf-8", "replace"), item[1]) for item in data or [] if isinstance(item, tuple)]


def select(folder_raw, readonly=True):
    typ, data = imap().select(_quote(folder_raw), readonly=readonly)
    if typ != "OK":
        raise imaplib.IMAP4.error(f"cannot open folder {folder_raw}: {data}")
    try:
        return int(data[0])
    except (TypeError, ValueError, IndexError):
        return 0


def list_messages(folder_raw, page=1, query=""):
    """(rows, total): rows are dicts with uid, flags, from, subject, date; newest first."""
    total = select(folder_raw)
    header_items = "(UID FLAGS BODY.PEEK[HEADER.FIELDS (FROM SUBJECT DATE)])"
    conn = imap()
    rows = []
    if query:
        crit = ["X-GM-RAW"] if SESSION.is_gmail else ["TEXT"]
        if query.isascii():
            typ, data = conn.uid("SEARCH", None, *crit, _quote(query))
        else:
            conn.literal = query.encode("utf-8")
            typ, data = conn.uid("SEARCH", "CHARSET", "UTF-8", *crit)
        uids = [int(x) for x in (data[0] or b"").split()] if typ == "OK" and data else []
        total = len(uids)
        uids.sort(reverse=True)
        window = uids[(page - 1) * PAGE_SIZE: page * PAGE_SIZE]
        if not window:
            return [], total
        typ, data = conn.uid("FETCH", ",".join(map(str, window)), header_items)
    else:
        if total == 0:
            return [], 0
        hi = total - (page - 1) * PAGE_SIZE
        lo = max(hi - PAGE_SIZE + 1, 1)
        if hi < 1:
            return [], total
        typ, data = conn.fetch(f"{lo}:{hi}", header_items)
    for line, payload in _fetch_parts(data):
        uid = re.search(r"UID (\d+)", line)
        flags = re.search(r"FLAGS \(([^)]*)\)", line)
        msg = email.message_from_bytes(payload, policy=email.policy.default)
        rows.append({"uid": int(uid.group(1)) if uid else 0, "flags": (flags.group(1).split() if flags else []),
                     "from": _decode_header(msg, "from"), "subject": _decode_header(msg, "subject"), "date": _decode_header(msg, "date")})
    rows.sort(key=lambda r: r["uid"], reverse=True)
    return rows, total


def fetch_message(folder_raw, uid):
    """(parsed message, flags) - and the server marks it read."""
    select(folder_raw, readonly=False)
    typ, data = imap().uid("FETCH", str(uid), "(FLAGS BODY[])")
    for line, payload in _fetch_parts(data):
        flags = re.search(r"FLAGS \(([^)]*)\)", line)
        return email.message_from_bytes(payload, policy=email.policy.default), (flags.group(1).split() if flags else [])
    raise imaplib.IMAP4.error("that message is no longer there")


def body_of(msg, prefer="plain"):
    """(kind, text) of the best body: kind is 'plain' or 'html' (None, '' when there is none)."""
    order = ("plain", "html") if prefer == "plain" else ("html", "plain")
    part = msg.get_body(preferencelist=order)
    if part is None:
        return None, ""
    try:
        return part.get_content_subtype(), part.get_content()
    except Exception:
        payload = part.get_payload(decode=True) or b""
        return part.get_content_subtype(), payload.decode("utf-8", "replace")


def has_alternative(msg):
    kinds = {p.get_content_subtype() for p in msg.walk() if p.get_content_maintype() == "text" and not p.get_filename()}
    return "plain" in kinds and "html" in kinds


def attachments_of(msg):
    out = []
    for i, part in enumerate(msg.iter_attachments()):
        name = part.get_filename() or f"attachment-{i + 1}"
        try:
            size = len(part.get_payload(decode=True) or b"")
        except Exception:
            size = 0
        out.append((i, name, part.get_content_type(), size))
    return out


# ---------------------------------------------------------------------------------------------- message text -> page
URL_RE = re.compile(r'(https?://[^\s<>"\']+)')


def _linkify(escaped):
    def link(m):
        url = m.group(1)
        tail = ""
        while url and url[-1] in ".,;:!?)]":
            tail, url = url[-1] + tail, url[:-1]
        return f'<a href="{url}">{url}</a>{tail}'
    return URL_RE.sub(link, escaped)


def text_to_html(text):
    out = []
    for block in re.split(r"\n\s*\n", str(text).replace("\r\n", "\n").replace("\r", "\n")):
        lines = block.split("\n")
        if not any(ln.strip() for ln in lines):
            continue
        if all(ln.lstrip().startswith(">") for ln in lines if ln.strip()):
            inner = "<br>".join(_linkify(_e(re.sub(r"^\s*(>\s*)+", "", ln))) for ln in lines)
            out.append(f"<blockquote>{inner}</blockquote>")
        else:
            out.append("<p>" + "<br>".join(_linkify(_e(ln)) for ln in lines) + "</p>")
    return "".join(out)


_DROP_TAGS = {"script", "style", "head", "title", "meta", "link", "iframe", "object", "embed", "form", "input", "button", "select", "textarea",
              "noscript", "svg", "video", "audio", "canvas", "applet", "base", "frame", "frameset", "template"}
_HIDDEN = re.compile(r"display\s*:\s*none|visibility\s*:\s*hidden|font-size\s*:\s*0|max-height\s*:\s*0|opacity\s*:\s*0(?![.\d])|mso-hide\s*:\s*all", re.I)


def sanitize_html(raw, images=False):
    """(clean html, blocked image count). Scripts, styles, forms and hidden text go; links keep only web and mail addresses;
    pictures are replaced by their text unless `images`."""
    import wikipedia
    root = wikipedia.parse_tree(raw or "")
    stats = {"blocked": 0}

    def clean(node):
        for kid in list(node.kids):
            if not isinstance(kid, wikipedia.Node):
                continue
            if kid.tag in _DROP_TAGS or _HIDDEN.search(kid.attrs.get("style") or "") or "hidden" in kid.attrs:
                node.kids.remove(kid)
                continue
            if kid.tag == "img":
                src = (kid.attrs.get("src") or "").strip()
                try:
                    tiny = int(kid.attrs.get("width", "99")) <= 2 or int(kid.attrs.get("height", "99")) <= 2
                except ValueError:
                    tiny = False
                at = node.kids.index(kid)
                if tiny:
                    node.kids.pop(at)
                elif images and src.lower().startswith(("http://", "https://")):
                    kid.attrs = {"src": src, "alt": kid.attrs.get("alt", "")}
                else:
                    if src.lower().startswith(("http://", "https://")):
                        stats["blocked"] += 1
                    alt = kid.attrs.get("alt", "").strip()
                    node.kids[at] = f"[{alt}]" if alt else ""
                continue
            keep = {}
            if kid.tag == "a":
                href = (kid.attrs.get("href") or "").strip()
                if href.lower().startswith(("http://", "https://", "mailto:")):
                    keep["href"] = href
            elif kid.tag in ("td", "th"):
                for k in ("colspan", "rowspan"):
                    if kid.attrs.get(k, "").isdigit():
                        keep[k] = kid.attrs[k]
            kid.attrs = keep
            clean(kid)
    clean(root)
    body = next((n for n in root.walk() if n.tag == "body"), root)
    html = wikipedia.serialize(body)
    html = re.sub(r"<(span|font|center|div)>\s*</\1>", "", html)
    return html, stats["blocked"]


# ---------------------------------------------------------------------------------------------- pages
def _nav(folder_raw="INBOX", query=""):
    s = SESSION
    links = ['<a href="about:mail">Inbox</a>', '<a href="about:mail/compose">Compose</a>']
    try:
        for role, label in (("starred", "Starred"), ("sent", "Sent"), ("drafts", "Drafts"), ("all", "All mail"), ("spam", "Spam"), ("trash", "Trash")):
            f = folder_by_role(role)
            if f is not None:
                links.append(f'<a href="about:mail?f={urllib.parse.quote(f.raw)}">{label}</a>')
    except Exception:
        pass
    links.append('<a href="about:mail/folders">All folders</a>')
    form = ('<form action="about:mail" method="get">'
            f'<input type="hidden" name="f" value="{_e(folder_raw)}"><input name="q" value="{_e(query)}" placeholder="Search mail"> <button>Search</button></form>')
    return (f'<p>{" | ".join(links)} | <a href="about:mail/logout">Sign out</a> <span class="dim">{_e(s.user)}</span></p>' + form + "<hr>" + _take_flash())


def sign_in_page(prefill="", error="", hint=""):
    notes = ""
    prov = provider_for(prefill) if "@" in prefill else PROVIDERS.get(hint.lower())
    if prov and prov[5]:
        notes = f'<p class="tag">{_e(prov[5])}</p>'
    body = ("<h1>Mail</h1>"
            "<p>Read and send mail from Gmail, Outlook, Yahoo, iCloud and others without a web page: this talks to the mail server "
            "directly. Your password stays in this program's memory and is never saved.</p>"
            + (f'<p class="bad">{_e(error)}</p>' if error else "") + notes +
            '<form action="about:mail/login" method="post">'
            f'<p>Address:   <input name="address" value="{_e(prefill)}" placeholder="you@gmail.com"></p>'
            '<p>Password:  <input type="password" name="password"></p>'
            '<p class="dim">Gmail: use an App Password (not your normal password): turn on 2-Step Verification, then create one at '
            'myaccount.google.com/apppasswords.</p>'
            '<p class="dim">Other servers only (leave empty for Gmail, Outlook, Yahoo, iCloud, Fastmail, AOL, Zoho):</p>'
            '<p>IMAP server: <input name="imap" placeholder="imap.example.com"></p>'
            '<p>SMTP server: <input name="smtp" placeholder="smtp.example.com:465"></p>'
            '<p><button>Sign in</button></p></form>')
    return _page("Mail", body)


def inbox_page(folder_raw, page, query):
    rows, total = list_messages(folder_raw, page, query)
    folders = load_folders()
    shown = next((f.name for f in folders if f.raw == folder_raw), folder_raw)
    title = "Search: " + query if query else ("Inbox" if folder_raw.upper() == "INBOX" else shown)
    out = _nav(folder_raw, query) + f"<h1>{_e(title)}</h1>"
    unseen = ""
    if not query and folder_raw.upper() == "INBOX":
        try:
            typ, data = imap().status(_quote(folder_raw), "(UNSEEN)")
            m = re.search(rb"UNSEEN (\d+)", data[0] if data else b"")
            unseen = f" · {int(m.group(1))} unread" if m else ""
        except Exception:
            pass
    out += f'<p class="dim">{total:,} message{"s" if total != 1 else ""}{unseen}</p>'
    items = []
    for r in rows:
        unread = "\\Seen" not in r["flags"]
        star = "★ " if "\\Flagged" in r["flags"] else ""
        who = _who(r["from"])[0] or "(unknown)"
        href = f"about:mail/message?f={urllib.parse.quote(folder_raw)}&uid={r['uid']}"
        subject = r["subject"] or "(no subject)"
        mark = '<span class="unread">● ' if unread else '<span class="dim">'
        items.append(f'<li>{mark}{_e(who)}</span> <span class="dim">· {_e(_when(r["date"]))}</span><br>'
                     f'{star}<a href="{_e(href)}">{_e(subject)}</a></li>')
    out += "<ul>" + "".join(items) + "</ul>" if items else '<p class="dim">No messages.</p>'
    pages = max((total + PAGE_SIZE - 1) // PAGE_SIZE, 1)
    nav = []
    base = f"about:mail?f={urllib.parse.quote(folder_raw)}" + (f"&q={urllib.parse.quote(query)}" if query else "")
    if page > 1:
        nav.append(f'<a href="{_e(base)}&page={page - 1}">Newer</a>')
    nav.append(f"page {page} of {pages}")
    if page < pages:
        nav.append(f'<a href="{_e(base)}&page={page + 1}">Older</a>')
    out += '<p class="dim">' + " | ".join(nav) + "</p>"
    if SESSION.is_gmail and not query:
        out += '<p class="dim">Gmail search works here: from:name  is:unread  has:attachment  newer_than:7d  label:work</p>'
    return title, _page(title, out)


def folders_page():
    out = _nav() + "<h1>All folders</h1><ul>"
    for f in load_folders():
        out += f'<li><a href="about:mail?f={urllib.parse.quote(f.raw)}">{_e(f.name)}</a>' + (f' <span class="dim">({f.role})</span>' if f.role else "") + "</li>"
    return "Folders", _page("Folders", out + "</ul>")


def message_page(folder_raw, uid, view, images):
    msg, flags = fetch_message(folder_raw, uid)
    subject = _decode_header(msg, "subject") or "(no subject)"
    prefer = "html" if view == "html" else "plain"
    kind, content = body_of(msg, prefer)
    blocked = 0
    if kind == "html":
        text_html, blocked = sanitize_html(content, images)
    elif kind == "plain":
        text_html = text_to_html(content)
    else:
        text_html = '<p class="dim">(This message has no text.)</p>'
    to = _decode_header(msg, "to")
    cc = _decode_header(msg, "cc")
    who = _decode_header(msg, "from")
    q = f"f={urllib.parse.quote(folder_raw)}&uid={uid}"
    meta = f"<p><b>{_e(who)}</b><br>"
    meta += f'<span class="dim">to {_e(to)}' + (f" · cc {_e(cc)}" if cc else "") + f" · {_e(_decode_header(msg, 'date'))}</span></p>"
    star_label = "Unstar" if "\\Flagged" in flags else "Star"
    actions = ('<form action="about:mail/act" method="post">'
               f'<input type="hidden" name="f" value="{_e(folder_raw)}"><input type="hidden" name="uid" value="{uid}">'
               '<button name="act" value="delete">Delete</button> <button name="act" value="archive">Archive</button> '
               '<button name="act" value="spam">Spam</button> <button name="act" value="unread">Mark unread</button> '
               f'<button name="act" value="star">{star_label}</button></form>')
    links = (f'<p><a href="about:mail/compose?mode=reply&{q}">Reply</a> | <a href="about:mail/compose?mode=all&{q}">Reply all</a> | '
             f'<a href="about:mail/compose?mode=forward&{q}">Forward</a> | <a href="about:mail?f={urllib.parse.quote(folder_raw)}">Back to the list</a>')
    if kind == "html" and has_alternative(msg):
        links += f' | <a href="about:mail/message?{q}&view=text">Plain-text version</a>'
    elif kind == "plain" and has_alternative(msg):
        links += f' | <a href="about:mail/message?{q}&view=html">Formatted version</a>'
    links += "</p>"
    atts = attachments_of(msg)
    att_html = ""
    if atts:
        att_html = "<h3>Attachments</h3><ul>" + "".join(
            f'<li><a href="about:mail/attachment?{q}&n={i}">{_e(name)}</a> <span class="dim">{_e(ctype)}, {_size(size)}</span></li>' for i, name, ctype, size in atts) + "</ul>"
    note = ""
    if blocked and not images:
        note = f'<p class="tag">{blocked} picture{"s" if blocked != 1 else ""} not loaded (they let senders see that you opened this). <a href="about:mail/message?{q}&view=html&images=1">Load pictures</a></p>'
    body = _nav(folder_raw) + f"<h1>{_e(subject)}</h1>" + meta + links + actions + note + att_html + "<hr>" + text_html
    return subject, _page(subject, body)


def _size(n):
    return f"{n} B" if n < 1024 else f"{n / 1024:.0f} KB" if n < 1024 * 1024 else f"{n / 1024 / 1024:.1f} MB"


def compose_page(prefill=None, error=""):
    d = prefill or {}
    out = _nav() + "<h1>" + _e(d.get("heading", "New message")) + "</h1>"
    if error:
        out += f'<p class="bad">{_e(error)}</p>'
    out += ('<form action="about:mail/send" method="post">'
            f'<p>To:      <input name="to" value="{_e(d.get("to", ""))}"></p>'
            f'<p>Cc:      <input name="cc" value="{_e(d.get("cc", ""))}"></p>'
            f'<p>Bcc:     <input name="bcc" value="{_e(d.get("bcc", ""))}"></p>'
            f'<p>Subject: <input name="subject" value="{_e(d.get("subject", ""))}"></p>'
            f'<input type="hidden" name="in_reply_to" value="{_e(d.get("in_reply_to", ""))}">'
            f'<input type="hidden" name="references" value="{_e(d.get("references", ""))}">'
            f'<p><textarea name="body" rows="14" cols="76">{_e(d.get("body", ""))}</textarea></p>'
            '<p><button>Send</button></p></form>'
            '<p class="dim">Separate several addresses with commas. Plain text only.</p>')
    return "Compose", _page("Compose", out)


def reply_draft(folder_raw, uid, mode):
    msg, flags = fetch_message(folder_raw, uid)
    me = SESSION.user.lower()
    _name, from_addr = _who(_decode_header(msg, "reply-to") or _decode_header(msg, "from"))
    subject = _decode_header(msg, "subject")
    kind, content = body_of(msg, "plain")
    if kind == "html":
        content = re.sub(r"<[^>]+>", " ", sanitize_html(content)[0])
        content = re.sub(r"[ \t]+", " ", _html.unescape(content))
    who = _decode_header(msg, "from")
    when = _decode_header(msg, "date")
    quoted = "\n".join("> " + ln for ln in (content or "").strip().splitlines()[:200])
    d = {"in_reply_to": _decode_header(msg, "message-id"), "references": (_decode_header(msg, "references") + " " + _decode_header(msg, "message-id")).strip()}
    if mode == "forward":
        d.update(heading="Forward", subject=subject if subject.lower().startswith("fwd:") else "Fwd: " + subject,
                 body=f"\n\n---------- Forwarded message ----------\nFrom: {who}\nDate: {when}\nSubject: {subject}\n\n{content or ''}", in_reply_to="", references="")
        return d
    d.update(heading="Reply", to=from_addr, subject=subject if subject.lower().startswith("re:") else "Re: " + subject,
             body=f"\n\nOn {when}, {who} wrote:\n{quoted}")
    if mode == "all":
        others = [a for _n, a in email.utils.getaddresses([_decode_header(msg, "to"), _decode_header(msg, "cc")]) if a and a.lower() != me and a.lower() != from_addr.lower()]
        d["cc"] = ", ".join(others)
        d["heading"] = "Reply all"
    return d


# ---------------------------------------------------------------------------------------------- doing things
def act(folder_raw, uid, action):
    """delete / archive / spam / unread / star on one message. Returns a sentence for the next page."""
    select(folder_raw, readonly=False)
    conn = imap()
    uid = str(uid)
    folders = load_folders()
    role_here = next((f.role for f in folders if f.raw == folder_raw), "")

    def remove_here():
        conn.uid("STORE", uid, "+FLAGS.SILENT", "(\\Deleted)")
        conn.expunge()

    def move_to(folder):
        if folder is None:
            return False
        caps = getattr(conn, "capabilities", ())
        if "MOVE" in caps:
            typ, _ = conn.uid("MOVE", uid, _quote(folder.raw))
            if typ == "OK":
                return True
        typ, _ = conn.uid("COPY", uid, _quote(folder.raw))
        if typ != "OK":
            return False
        remove_here()
        return True

    if action == "delete":
        if role_here == "trash":
            remove_here()
            return "Message deleted for good."
        if move_to(folder_by_role("trash")):
            return "Moved to the trash."
        remove_here()
        return "Message deleted."
    if action == "archive":
        if SESSION.is_gmail and folder_raw.upper() == "INBOX":
            remove_here()                                   # in Gmail that just takes it out of the inbox: it stays in All Mail
            return "Archived."
        if move_to(folder_by_role("archive") or folder_by_role("all")):
            return "Archived."
        return "This account has no archive folder."
    if action == "spam":
        return "Moved to spam." if move_to(folder_by_role("spam")) else "This account has no spam folder."
    if action == "unread":
        conn.uid("STORE", uid, "-FLAGS.SILENT", "(\\Seen)")
        return "Marked as unread."
    if action == "star":
        typ, data = conn.uid("FETCH", uid, "(FLAGS)")
        current = b"".join(x if isinstance(x, bytes) else x[0] for x in (data or []))
        if b"\\Flagged" in current:
            conn.uid("STORE", uid, "-FLAGS.SILENT", "(\\Flagged)")
            return "Star removed."
        conn.uid("STORE", uid, "+FLAGS.SILENT", "(\\Flagged)")
        return "Starred."
    return "Nothing to do."


def send(fields):
    """Send a message by SMTP; returns the recipients' count. Raises ValueError for bad input."""
    s = SESSION
    to = [a for _n, a in email.utils.getaddresses([fields.get("to", "")]) if a]
    cc = [a for _n, a in email.utils.getaddresses([fields.get("cc", "")]) if a]
    bcc = [a for _n, a in email.utils.getaddresses([fields.get("bcc", "")]) if a]
    if not (to or cc or bcc):
        raise ValueError("Add at least one recipient.")
    for a in to + cc + bcc:
        if not re.match(r"^[^@\s,;<>]+@[^@\s,;<>]+\.[^@\s,;<>]+$", a):
            raise ValueError(f"'{a}' doesn't look like an email address.")
    msg = EmailMessage()
    msg["From"] = s.user
    if to:
        msg["To"] = ", ".join(to)
    if cc:
        msg["Cc"] = ", ".join(cc)
    msg["Subject"] = fields.get("subject", "").strip()
    msg["Date"] = email.utils.formatdate(localtime=True)
    msg["Message-ID"] = email.utils.make_msgid(domain=s.user.rsplit("@", 1)[-1])
    if fields.get("in_reply_to"):
        msg["In-Reply-To"] = fields["in_reply_to"].strip()
    if fields.get("references"):
        msg["References"] = fields["references"].strip()
    msg.set_content(fields.get("body", "").replace("\r\n", "\n"))
    recipients = to + cc + bcc
    if s.smtp_ssl:
        server = smtplib.SMTP_SSL(s.smtp_host, s.smtp_port, timeout=TIMEOUT)
    else:
        server = smtplib.SMTP(s.smtp_host, s.smtp_port, timeout=TIMEOUT)
    try:
        if not s.smtp_ssl:
            server.starttls()
        server.login(s.user, s.password)
        server.send_message(msg, from_addr=s.user, to_addrs=recipients)
    finally:
        try:
            server.quit()
        except Exception:
            pass
    if not s.is_gmail:                                      # Gmail files sent mail itself; others need it put in Sent
        try:
            sent = folder_by_role("sent")
            if sent is not None:
                imap().append(_quote(sent.raw), "\\Seen", imaplib.Time2Internaldate(time.time()), msg.as_bytes())
        except Exception:
            pass
    return len(recipients)


def save_attachment(loader, folder_raw, uid, n):
    from pathlib import Path
    import router
    msg, _flags = fetch_message(folder_raw, uid)
    parts = list(msg.iter_attachments())
    if not 0 <= n < len(parts):
        raise ValueError("That attachment is not there.")
    part = parts[n]
    name = os.path.basename(part.get_filename() or f"attachment-{n + 1}")
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", name).strip(" .") or f"attachment-{n + 1}"
    folder = Path(loader.profile.downloads)
    folder.mkdir(parents=True, exist_ok=True)
    path = router.unique_path(folder, name)
    Path(path).write_bytes(part.get_payload(decode=True) or b"")
    return str(path)


# ---------------------------------------------------------------------------------------------- the front door
def _form(body):
    if not body:
        return {}
    text = body.decode("utf-8", "replace") if isinstance(body, (bytes, bytearray)) else str(body)
    return {k: v[0] for k, v in urllib.parse.parse_qs(text, keep_blank_values=True).items()}


def _redirect(url, target):
    import router
    return router.Resource(url, redirect=target)


def _sign_in(address, password, imap_server="", smtp_server=""):
    s = SESSION
    address = address.strip()
    if "@" not in address or not password:
        raise ValueError("Enter your email address and password.")
    prov = provider_for(address)
    s.reset()
    s.user, s.password = address, password
    if imap_server.strip():
        host, _, port = imap_server.strip().partition(":")
        s.imap_host, s.imap_port = host, int(port) if port.isdigit() else 993
        sh, _, sp = (smtp_server.strip() or "smtp." + host.split(".", 1)[-1]).partition(":")
        s.smtp_host, s.smtp_port = sh, int(sp) if sp.isdigit() else 465
        s.smtp_ssl = s.smtp_port != 587
    elif prov:
        s.imap_host, s.imap_port, s.smtp_host, s.smtp_port, s.smtp_ssl = prov[:5]
    else:
        raise ValueError("I don't know this provider's mail servers: fill in the IMAP and SMTP server boxes.")
    try:
        s.imap = _connect()
        load_folders(force=True)
    except Exception:
        user = s.user
        s.reset()
        s.user = user                                       # for the error text only
        raise


def handle(loader, url, method="GET", body=None, content_type=None):
    """The router's entry for about:mail... addresses. A page view whose connection turned out to be dead is tried once more
    on a new one (never a send or an action: those could happen twice)."""
    retry = (method or "GET").upper() == "GET"
    try:
        return _handle(loader, url, method, body, content_type, raise_dropped=retry)
    except CONNECTION_ERRORS:
        with SESSION.lock:
            try:
                if SESSION.imap is not None:
                    SESSION.imap.logout()
            except Exception:
                pass
            SESSION.imap = None
        return _handle(loader, url, method, body, content_type, raise_dropped=False)


def _handle(loader, url, method, body, content_type, raise_dropped=False):
    import router
    s = SESSION
    parts = urllib.parse.urlsplit(url)
    path = parts.path.strip("/")
    q = {k: v[0] for k, v in urllib.parse.parse_qs(parts.query, keep_blank_values=True).items()}
    route = path[len("mail"):].strip("/") if path.startswith("mail") else path
    method = (method or "GET").upper()
    try:
        # -- signing in and out
        if route == "login" and method == "POST":
            f = _form(body)
            try:
                _sign_in(f.get("address", ""), f.get("password", ""), f.get("imap", ""), f.get("smtp", ""))
            except ValueError as exc:
                say(str(exc), True)
                return _redirect(url, "about:mail?hint=" + urllib.parse.quote(f.get("address", "").strip()))
            except Exception as exc:
                say(friendly_error(exc, signing_in=True), True)
                return _redirect(url, "about:mail?hint=" + urllib.parse.quote(f.get("address", "").strip()))
            say(f"Signed in as {s.user}.")
            return _redirect(url, "about:mail")
        if route == "logout":
            try:
                if s.imap is not None:
                    s.imap.logout()
            except Exception:
                pass
            s.reset()
            say("Signed out.")
            return _redirect(url, "about:mail")
        if not s.signed_in:
            user, pw = os.environ.get("TUIBROWSER_MAIL_USER", ""), os.environ.get("TUIBROWSER_MAIL_PASSWORD", "")
            if user and pw and not q.get("hint") and route == "":
                try:
                    _sign_in(user, pw, os.environ.get("TUIBROWSER_MAIL_IMAP", ""), os.environ.get("TUIBROWSER_MAIL_SMTP", ""))
                except Exception as exc:
                    say(friendly_error(exc, signing_in=True) if not isinstance(exc, ValueError) else str(exc), True)
            if not s.signed_in:
                hint = q.get("hint", "")
                flash = s.flash
                s.flash = s.flash_bad = ""
                return router.Resource("about:mail", sign_in_page(prefill=hint if "@" in hint else user, error=flash, hint=hint if "@" not in hint else ""), "Mail")
        # -- the rest needs an account
        if route == "":
            folder = q.get("f") or "INBOX"
            page = max(int(q.get("page", "1")) if q.get("page", "1").isdigit() else 1, 1)
            title, html = inbox_page(folder, page, q.get("q", "").strip())
            return router.Resource(url, html, title)
        if route == "folders":
            title, html = folders_page()
            return router.Resource(url, html, title)
        if route == "message":
            title, html = message_page(q.get("f") or "INBOX", int(q.get("uid", "0")), q.get("view", ""), q.get("images") == "1")
            return router.Resource(url, html, title)
        if route == "compose":
            if q.get("draft") and s.draft:
                d, error = s.draft.pop("fields", {}), s.draft.pop("error", "")
                s.draft = None
                title, html = compose_page(d, error)
            elif q.get("mode") in ("reply", "all", "forward"):
                title, html = compose_page(reply_draft(q.get("f") or "INBOX", int(q.get("uid", "0")), q["mode"]))
            else:
                title, html = compose_page({"to": q.get("to", ""), "subject": q.get("subject", ""), "body": q.get("body", "")})
            return router.Resource(url, html, title)
        if route == "send" and method == "POST":
            f = _form(body)
            try:
                count = send(f)
            except ValueError as exc:
                s.draft = {"fields": f, "error": str(exc)}
                return _redirect(url, "about:mail/compose?draft=1")
            except Exception as exc:
                s.draft = {"fields": f, "error": "Not sent: " + friendly_error(exc)}
                return _redirect(url, "about:mail/compose?draft=1")
            say(f"Sent to {count} recipient{'s' if count != 1 else ''}.")
            return _redirect(url, "about:mail")
        if route == "act" and method == "POST":
            f = _form(body)
            folder = f.get("f") or "INBOX"
            say(act(folder, int(f.get("uid", "0")), f.get("act", "")))
            return _redirect(url, "about:mail?f=" + urllib.parse.quote(folder) if f.get("act") != "star" and f.get("act") != "unread"
                             else f"about:mail/message?f={urllib.parse.quote(folder)}&uid={int(f.get('uid', '0'))}")
        if route == "attachment":
            folder, uid = q.get("f") or "INBOX", int(q.get("uid", "0"))
            path = save_attachment(loader, folder, uid, int(q.get("n", "0")))
            say(f"Saved to {path}")
            return _redirect(url, f"about:mail/message?f={urllib.parse.quote(folder)}&uid={uid}")
        return router.Resource(url, _page("Mail", _nav() + '<h1>Not found</h1><p class="bad">There is no such mail page.</p>'), "Mail")
    except Exception as exc:
        if raise_dropped and isinstance(exc, CONNECTION_ERRORS):
            raise
        text = friendly_error(exc) if not isinstance(exc, (ValueError, KeyError)) else str(exc)
        body_html = (_nav() if s.signed_in else "") + f'<h1>Mail trouble</h1><p class="bad">{_e(text)}</p><p><a href="about:mail">Back to the inbox</a></p>'
        return router.Resource(url, _page("Mail", body_html), "Mail")
