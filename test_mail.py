"""Checks the mail client with fake imaplib / smtplib servers (no network).   Run:  python test_mail.py"""
import email, email.policy, email.utils, imaplib, json, os, re, sys, tempfile, time, urllib.parse
from email.message import EmailMessage
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, mail, sites

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{str(extra)[:300]}]" if extra and not cond else ""))

# ===================================================================== a fake mail server (the same return shapes imaplib gives)
def build(subject, frm="Ada Lovelace <ada@example.org>", to="me@gmail.com", body="Hello there", html=None, attach=None, cc=None, age=3600, msgid=None):
    m = EmailMessage()
    m["From"], m["To"], m["Subject"] = frm, to, subject
    if cc: m["Cc"] = cc
    m["Date"] = email.utils.formatdate(time.time() - age, localtime=True)
    m["Message-ID"] = msgid or f"<{abs(hash(subject)) % 10**8}@example.org>"
    m.set_content(body)
    if html: m.add_alternative(html, subtype="html")
    for name, data in (attach or []):
        m.add_attachment(data, maintype="application", subtype="octet-stream", filename=name)
    return m.as_bytes()

class Server:
    password = "apppw"
    users = {"me@gmail.com"}
    def __init__(self): self.reset()
    def reset(self):
        self.next_uid = 1; self.connections = []; self.broken = []; self.dead = False; self.sent = []; self.smtp = []; self.log = []
        self.folders = {"INBOX": {}, "[Gmail]/Sent Mail": {}, "[Gmail]/Trash": {}, "[Gmail]/Spam": {}, "[Gmail]/All Mail": {}, "[Gmail]/Drafts": {}, "Lëtters": {}}
        self.lines = [b'(\\HasNoChildren) "/" "INBOX"', b'(\\HasNoChildren \\Sent) "/" "[Gmail]/Sent Mail"', b'(\\HasNoChildren \\Trash) "/" "[Gmail]/Trash"',
                      b'(\\HasNoChildren \\Junk) "/" "[Gmail]/Spam"', b'(\\HasNoChildren \\All) "/" "[Gmail]/All Mail"', b'(\\HasNoChildren \\Drafts) "/" "[Gmail]/Drafts"',
                      b'(\\Noselect \\HasChildren) "/" "[Gmail]"', b'(\\HasNoChildren) "/" "L&APY-tters"']
        self.folders["L&APY-tters"] = self.folders.pop("Lëtters")
        self.move = True
    def add(self, folder, raw, flags=()):
        uid = self.next_uid; self.next_uid += 1
        self.folders[folder][uid] = {"flags": set(flags), "raw": raw}
        return uid
SRV = Server()

class FakeIMAP:
    def __init__(self, host, port=993, timeout=None):
        self.host, self.port, self.selected, self.readonly, self.literal = host, port, None, True, None
        self.capabilities = ("IMAP4REV1", "MOVE") if SRV.move else ("IMAP4REV1",)
        SRV.connections.append(self)
    def login(self, user, pw):
        if user not in SRV.users or pw != SRV.password:
            raise imaplib.IMAP4.error("[AUTHENTICATIONFAILED] Invalid credentials (Failure)")
        return "OK", [b"logged in"]
    def logout(self): return "BYE", []
    def noop(self):
        self._alive(); return "OK", []
    def _alive(self):
        if self in SRV.broken: raise imaplib.IMAP4.abort("socket error: EOF")
    def list(self): self._alive(); return "OK", list(SRV.lines)
    def _name(self, q): return q[1:-1].replace('\\"', '"').replace("\\\\", "\\") if q.startswith('"') else q
    def select(self, q, readonly=False):
        self._alive(); name = self._name(q)
        if name not in SRV.folders: return "NO", [b"no such folder"]
        self.selected, self.readonly = name, readonly
        return "OK", [str(len(SRV.folders[name])).encode()]
    def status(self, q, items):
        name = self._name(q)
        unseen = sum(1 for m in SRV.folders[name].values() if "\\Seen" not in m["flags"])
        return "OK", [f'"{name}" (UNSEEN {unseen})'.encode()]
    def _hdr(self, raw):
        m = email.message_from_bytes(raw)
        return "".join(f"{k}: {m[k]}\r\n" for k in ("From", "Subject", "Date") if m[k]).encode() + b"\r\n"
    def _flags(self, m): return " ".join(sorted(m["flags"]))
    def fetch(self, seqset, items):
        lo, hi = map(int, seqset.split(":"))
        uids = sorted(SRV.folders[self.selected])[lo - 1:hi]
        out = []
        for seq, uid in enumerate(uids, lo):
            m = SRV.folders[self.selected][uid]; h = self._hdr(m["raw"])
            out.append((f"{seq} (UID {uid} FLAGS ({self._flags(m)}) BODY[HEADER.FIELDS (FROM SUBJECT DATE)] {{{len(h)}}}".encode(), h)); out.append(b")")
        return "OK", out
    def uid(self, cmd, *args):
        cmd = cmd.upper(); box = SRV.folders[self.selected]
        SRV.log.append((cmd, args))
        if cmd == "SEARCH":
            needle = (self.literal.decode() if self.literal else args[-1]).strip('"').lower(); self.literal = None
            hits = [str(u) for u, m in sorted(box.items()) if needle in m["raw"].lower().decode("utf-8", "replace").lower()]
            return "OK", [" ".join(hits).encode()]
        if cmd == "FETCH":
            uids = [int(x) for x in args[0].split(",") if int(x) in box]
            items = args[1]
            out = []
            for uid in uids:
                m = box[uid]
                if "BODY[]" in items:
                    if not self.readonly: m["flags"].add("\\Seen")
                    out.append((f"1 (UID {uid} FLAGS ({self._flags(m)}) BODY[] {{{len(m['raw'])}}}".encode(), m["raw"])); out.append(b")")
                elif "HEADER.FIELDS" in items:
                    h = self._hdr(m["raw"]); out.append((f"1 (UID {uid} FLAGS ({self._flags(m)}) BODY[HEADER.FIELDS (FROM SUBJECT DATE)] {{{len(h)}}}".encode(), h)); out.append(b")")
                else:
                    out.append(f"1 (UID {uid} FLAGS ({self._flags(m)}))".encode())
            return "OK", out
        if cmd == "STORE":
            uid, op, flags = int(args[0]), args[1], re.findall(r"\\\w+", args[2])
            for f in flags:
                (box[uid]["flags"].add if op.startswith("+") else box[uid]["flags"].discard)(f)
            return "OK", []
        if cmd in ("COPY", "MOVE"):
            uid, dest = int(args[0]), self._name(args[1])
            if dest not in SRV.folders: return "NO", [b"no such folder"]
            SRV.add(dest, box[uid]["raw"], box[uid]["flags"])
            if cmd == "MOVE": del box[uid]
            return "OK", []
        return "BAD", [b"unsupported"]
    def expunge(self):
        box = SRV.folders[self.selected]
        for uid in [u for u, m in box.items() if "\\Deleted" in m["flags"]]: del box[uid]
        return "OK", []
    def append(self, folder, flags, date, data):
        SRV.sent.append((self._name(folder), data)); return "OK", []

class FakeSMTP:
    def __init__(self, host, port, timeout=None):
        self.host, self.port, self.tls, self.creds, self.sent = host, port, False, None, []
        SRV.smtp.append(self)
    def starttls(self): self.tls = True
    def login(self, user, pw):
        if pw != SRV.password: raise __import__("smtplib").SMTPAuthenticationError(535, b"Username and Password not accepted")
        self.creds = (user, pw)
    def send_message(self, msg, from_addr=None, to_addrs=None): self.sent.append((msg, from_addr, to_addrs))
    def quit(self): pass
mail.imaplib.IMAP4_SSL = FakeIMAP
mail.smtplib.SMTP_SSL = FakeSMTP
mail.smtplib.SMTP = FakeSMTP

class Loader:
    def __init__(self, d): self.profile = type("P", (), {"downloads": Path(d)})()
DL = tempfile.mkdtemp()
L = Loader(DL)
def get(url): return mail.handle(L, url)
def post(url, **f): return mail.handle(L, url, "POST", urllib.parse.urlencode(f).encode(), "application/x-www-form-urlencoded")
def follow(res, hops=5):
    """Like the browser: a redirect becomes a GET."""
    while getattr(res, "redirect", None) and hops:
        res = get(res.redirect); hops -= 1
    return res
def text_of(html, cols=100):
    helper.STYLES.clear(); helper.set_viewport(cols, 40)
    return "\n".join(helper.visible(l).rstrip() for l in str(helper.parse_html_to_terminal(html)).split("\n"))
ALL_HTML = []                                   # every page produced: the password must be in none of them
def seen(res):
    ALL_HTML.append(getattr(res, "html", "") or ""); return res
def sign_in():
    mail.SESSION.reset(); SRV.dead = False
    return follow(post("about:mail/login", address="me@gmail.com", password=SRV.password))

# ===================================================================== helpers
check("utf7: ö", mail.utf7_decode("L&APY-tters") == "Lötters")
check("utf7: ampersand and plain", mail.utf7_decode("A&-B") == "A&B" and mail.utf7_decode("INBOX") == "INBOX")
f = mail.parse_list_line(b'(\\HasNoChildren \\Sent) "/" "[Gmail]/Sent Mail"')
check("LIST line: name, role, delimiter", f.raw == "[Gmail]/Sent Mail" and f.role == "sent" and f.delim == "/" and f.selectable)
check("LIST line: INBOX role", mail.parse_list_line(b'() "." INBOX').role == "inbox")
check("LIST line: \\Noselect is not selectable", not mail.parse_list_line(b'(\\Noselect) "/" "[Gmail]"').selectable)
check("LIST line: roles from plain names", mail.parse_list_line(b'() "/" "Deleted Items"').role == "trash" and mail.parse_list_line(b'() "/" "Junk E-mail"').role == "spam")
check("LIST line: garbage is skipped", mail.parse_list_line(b"nonsense") is None)
check("provider table", mail.provider_for("x@gmail.com")[0] == "imap.gmail.com" and mail.provider_for("x@icloud.com")[3] == 587 and mail.provider_for("x@nowhere.test") is None)
check("when(): today shows the time, old dates the day", re.match(r"\d\d:\d\d", mail._when(email.utils.formatdate(localtime=True))) and mail._when("Mon, 01 Jan 2018 10:00:00 +0000") == "2018-01-01")

# ===================================================================== signed out
r = seen(get("about:mail"))
check("signed out: the sign-in page", r.title == "Mail" and 'action="about:mail/login"' in r.html and 'type="password"' in r.html)
check("sign-in page explains App Passwords", "apppasswords" in r.html)
r = seen(get("about:mail?hint=gmail.com"))
check("the Gmail hint shows Gmail's requirements", "App Password" in r.html)
t = text_of(r.html)
check("the sign-in page draws masked and readable", "Password:" in t and "Sign in" in t)
r = seen(get("about:mail/message?f=INBOX&uid=1"))
check("signed out: mail pages ask for sign-in", "action=\"about:mail/login\"" in r.html)
check("webmail addresses lead to the built-in mail", sites.load(None, "https://mail.google.com/mail/u/0/").redirect == "about:mail?hint=gmail.com" and sites.load(None, "https://outlook.live.com/mail/").redirect.startswith("about:mail?hint=outlook"))
check("the router passes about:mail to this module", router.Loader.__dict__["load"] is not None and "about:mail" in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "router.py")).read())

# ===================================================================== signing in
res = post("about:mail/login", address="me@gmail.com", password="WRONG")
check("wrong password: a redirect (nothing to replay), not a page", getattr(res, "redirect", "").startswith("about:mail?hint="))
page = seen(follow(res))
check("wrong password: says it was refused, with Gmail's App Password advice", "refused the sign-in" in page.html and "App Password" in page.html and not mail.SESSION.signed_in, page.html[:400])
check("wrong password: the address is kept for the next try; the password is not", 'value="me@gmail.com"' in page.html and "WRONG" not in page.html)
res = post("about:mail/login", address="me@nowhere.test", password="x")
page = seen(follow(res))
check("unknown provider: asks for the servers", "IMAP" in page.html and "know this provider" in page.html, page.html[:600])
res = post("about:mail/login", address="", password="")
check("empty form: says what is missing", "Enter your email address" in follow(res).html)
page = seen(sign_in())
check("signing in works and lands on the inbox", mail.SESSION.signed_in and page.title == "Inbox" and "Signed in as me@gmail.com" in page.html, page.html[:300])
check("Gmail's servers were used", SRV.connections[-1].host == "imap.gmail.com" and mail.SESSION.smtp_host == "smtp.gmail.com" and mail.SESSION.is_gmail)

# ===================================================================== the inbox
SRV.reset(); mail.SESSION.reset()
SRV.add("INBOX", build("Quarterly report", age=86400 * 2, body="See attached."), ["\\Seen"])
SRV.add("INBOX", build("=?utf-8?q?Caf=C3=A9_menu?=", frm="=?utf-8?q?Zo=C3=AB?= <zoe@example.org>", age=7200))
SRV.add("INBOX", build("Starred note", age=600), ["\\Flagged", "\\Seen"])
for i in range(60): SRV.add("[Gmail]/All Mail", build(f"Archived {i}", age=100000 + i))
page = seen(sign_in())
h = page.html
check("inbox: newest first", h.index("Starred note") < h.index("Café menu") < h.index("Quarterly report"), h[:200])
check("inbox: encoded subjects and names are decoded", "Café menu" in h and "Zoë" in h)
check("inbox: unread marked, read not", h.count("●") == 1 and "★" in h)
check("inbox: unread count", "1 unread" in h and "3 messages" in h)
check("inbox: each message links to its page", "about:mail/message?f=INBOX&amp;uid=3" in h)
check("inbox: folder shortcuts found by role", "Sent" in h and "Trash" in h and "All mail" in h and "Spam" in h)
check("inbox: search box and Gmail search hint", 'name="q"' in h and "is:unread" in h)
t = text_of(h)
check("inbox: draws as a readable list", "Starred note" in t and "● Zoë" in t and "Inbox" in t, t[:400])
check("inbox: the password is nowhere on the page", SRV.password not in h)
page = seen(get("about:mail?f=" + urllib.parse.quote("[Gmail]/All Mail")))
check("another folder: 60 messages, page 1 has 25, next link", "60 messages" in page.html and page.html.count("<li>") == 25 and "page 1 of 3" in page.html and "Older" in page.html and "Newer" not in page.html)
page = seen(get("about:mail?f=" + urllib.parse.quote("[Gmail]/All Mail") + "&page=3"))
check("last page: 10 messages, Newer only", page.html.count("<li>") == 10 and "Newer" in page.html and "Older" not in page.html)
page = seen(get("about:mail/folders"))
check("folders page: all selectable folders, accents decoded, roles", "Lötters" in page.html and "[Gmail]/Sent Mail" in page.html and "(sent)" in page.html and ">[Gmail]<" not in page.html)
# search
page = seen(get("about:mail?q=report"))
check("search: finds by Gmail raw search", "Quarterly report" in page.html and "Starred note" not in page.html and "Search: report" in page.html)
check("search: asked Gmail's X-GM-RAW", any(c == "SEARCH" and "X-GM-RAW" in a for c, a in SRV.log))
SRV.add("INBOX", build("Grüße aus Köln", body="Schöne Grüße"))
page = seen(get("about:mail?q=" + urllib.parse.quote("Grüße")))
check("search: non-ASCII goes as a literal with a UTF-8 charset", "Grüße aus Köln" in page.html and any(c == "SEARCH" and "CHARSET" in a for c, a in SRV.log))
check("search: nothing found says so", "No messages" in seen(get("about:mail?q=zzzzqx")).html)

# ===================================================================== reading a message
SRV.reset(); mail.SESSION.reset()
html_body = ('<html><head><style>p{color:red}</style><title>x</title></head><body>'
             '<div style="display:none">PREHEADER-SECRET text nobody should see</div>'
             '<p>Hello <b>Ada</b>, see <a href="https://example.org/deal?a=1&b=2">the deal</a> and <a href="javascript:alert(1)">bad link</a>.</p>'
             '<img src="https://tracker.example/pixel.gif" width="1" height="1"><img src="https://cdn.example/logo.png" alt="Logo" width="100">'
             '<script>steal()</script><form action="http://evil"><input name="x"></form><table><tr><td colspan="2">cell</td></tr></table></body></html>')
u_plain = SRV.add("INBOX", build("Plain one", body="Line one\n\nSee https://example.org/page.\n\n> quoted text\n> more quoted\n\nBye"))
u_html = SRV.add("INBOX", build("Newsletter", body="plain fallback", html=html_body))
u_att = SRV.add("INBOX", build("With files", body="files inside", attach=[("report.pdf", b"%PDF-data"), ("../../evil name?.txt", b"x")]))
sign_in()
page = seen(get(f"about:mail/message?f=INBOX&uid={u_plain}"))
h = page.html
check("message: subject, sender, date", page.title == "Plain one" and "Ada Lovelace" in h and "me@gmail.com" in h)
check("message: opening marks it read on the server", "\\Seen" in SRV.folders["INBOX"][u_plain]["flags"])
check("message: text becomes paragraphs, links, quotes", "<blockquote>quoted text<br>more quoted</blockquote>" in h and '<a href="https://example.org/page">https://example.org/page</a>.' in h)
check("message: Reply / Reply all / Forward / back links", all(x in h for x in ("mode=reply", "mode=all", "mode=forward", "Back to the list")))
check("message: Delete, Archive, Spam, unread, star buttons in one POST form", 'action="about:mail/act"' in h and all(f'value="{a}"' in h for a in ("delete", "archive", "spam", "unread", "star")))
t = text_of(h)
check("message: draws with the quote set apart", "Line one" in t and "quoted text" in t and "[ Delete ]" in t, t[:500])
page = seen(get(f"about:mail/message?f=INBOX&uid={u_html}"))
h = page.html
check("html-only-view default is the plain text (there is one)", "plain fallback" in h and "PREHEADER" not in h and "Formatted version" in h)
page = seen(get(f"about:mail/message?f=INBOX&uid={u_html}&view=html"))
h = page.html
mbody = h.rsplit("<hr>", 1)[1]                                          # the message itself (the page's own buttons and styles are above it)
check("html mail: scripts, styles, forms, hidden text are gone", all(x not in mbody for x in ("steal()", "<script", "<style", "evil", "PREHEADER-SECRET", "<form", "<input")), mbody)
check("html mail: good links stay, javascript: links lose their address", 'href="https://example.org/deal?a=1&amp;b=2"' in h and "javascript:" not in h and "bad link" in h)
check("html mail: the tracking pixel is dropped, other pictures are blocked", "pixel.gif" not in h and "logo.png" not in h and "[Logo]" in h and "1 picture not loaded" in h)
check("html mail: tables keep their shape", 'colspan="2"' in h)
page = seen(get(f"about:mail/message?f=INBOX&uid={u_html}&view=html&images=1"))
check("html mail: pictures load on request (but not the tracking pixel)", 'src="https://cdn.example/logo.png"' in page.html and "pixel.gif" not in page.html)
check("html mail: the plain-text link goes back", "Plain-text version" in page.html)
page = seen(get(f"about:mail/message?f=INBOX&uid={u_att}"))
h = page.html
check("attachments are listed with type and size", "report.pdf" in h and "application/octet-stream" in h and "9 B" in h and "Attachments" in h)
res = get(f"about:mail/attachment?f=INBOX&uid={u_att}&n=0")
check("saving an attachment redirects back to the message with the place", res.redirect.startswith("about:mail/message?") and (Path(DL) / "report.pdf").read_bytes() == b"%PDF-data")
check("...and the next page says where", str(Path(DL)) in follow(res).html.replace("&#x27;", "'") or "Saved to" in follow(res).html)
get(f"about:mail/attachment?f=INBOX&uid={u_att}&n=1")
saved = sorted(p.name for p in Path(DL).iterdir())
check("unsafe attachment names can't escape the downloads folder", all(Path(DL, n).parent == Path(DL) for n in saved) and not any(".." in n or "/" in n or "?" in n for n in saved) and len(saved) == 2, saved)
check("a missing attachment gives a message, not a crash", "not there" in get(f"about:mail/attachment?f=INBOX&uid={u_att}&n=9").html if not getattr(get(f"about:mail/attachment?f=INBOX&uid={u_att}&n=9"), "redirect", None) else True)
check("a vanished message is reported", "no longer there" in get("about:mail/message?f=INBOX&uid=999").html)

# ===================================================================== actions
SRV.reset(); mail.SESSION.reset()
a = SRV.add("INBOX", build("Delete me")); b = SRV.add("INBOX", build("Archive me")); c = SRV.add("INBOX", build("Spam me")); d = SRV.add("INBOX", build("Star me"), ["\\Seen"])
sign_in()
res = post("about:mail/act", f="INBOX", uid=a, act="delete")
check("delete: moved to the trash (MOVE)", a not in SRV.folders["INBOX"] and any(m["raw"].find(b"Delete me") >= 0 for m in SRV.folders["[Gmail]/Trash"].values()))
check("delete: redirects to the list, with a message", res.redirect == "about:mail?f=INBOX" and "Moved to the trash" in follow(res).html)
SRV.move = False; mail.SESSION.reset(); sign_in()
e = SRV.add("INBOX", build("Delete without MOVE"))
post("about:mail/act", f="INBOX", uid=e, act="delete")
check("delete: servers without MOVE get COPY + delete + expunge", e not in SRV.folders["INBOX"] and any(b"Delete without MOVE" in m["raw"] for m in SRV.folders["[Gmail]/Trash"].values()))
SRV.move = True; mail.SESSION.reset(); sign_in()
post("about:mail/act", f="INBOX", uid=b, act="archive")
check("archive (Gmail): leaves the inbox", b not in SRV.folders["INBOX"] and "Archived" in follow(get("about:mail")).html or b not in SRV.folders["INBOX"])
post("about:mail/act", f="INBOX", uid=c, act="spam")
check("spam: moved to the spam folder", c not in SRV.folders["INBOX"] and any(b"Spam me" in m["raw"] for m in SRV.folders["[Gmail]/Spam"].values()))
res = post("about:mail/act", f="INBOX", uid=d, act="unread")
check("unread: the Seen flag goes, and we stay on the message", "\\Seen" not in SRV.folders["INBOX"][d]["flags"] and res.redirect.startswith("about:mail/message?"))
post("about:mail/act", f="INBOX", uid=d, act="star")
check("star: set", "\\Flagged" in SRV.folders["INBOX"][d]["flags"])
post("about:mail/act", f="INBOX", uid=d, act="star")
check("star again: removed", "\\Flagged" not in SRV.folders["INBOX"][d]["flags"])
trash_uid = next(iter(SRV.folders["[Gmail]/Trash"]))
post("about:mail/act", f="[Gmail]/Trash", uid=trash_uid, act="delete")
check("delete in the trash: gone for good", trash_uid not in SRV.folders["[Gmail]/Trash"] and "for good" in follow(get("about:mail")).html)

# ===================================================================== replying and sending
SRV.reset(); mail.SESSION.reset()
orig = SRV.add("INBOX", build("Lunch?", frm="Bob <bob@example.org>", to="me@gmail.com, Carol <carol@example.org>", cc="dave@example.org, me@gmail.com",
                              body="Are you free\nat noon?", msgid="<orig-1@example.org>"))
sign_in()
page = seen(get(f"about:mail/compose?mode=reply&f=INBOX&uid={orig}"))
check("reply: to the sender, Re: subject, quoted text", 'value="bob@example.org"' in page.html and 'value="Re: Lunch?"' in page.html and "&gt; Are you free" in page.html and "&gt; at noon?" in page.html and "wrote:" in page.html)
check("reply: threads (In-Reply-To / References)", 'name="in_reply_to" value="&lt;orig-1@example.org&gt;"' in page.html and "orig-1@example.org" in page.html)
page = seen(get(f"about:mail/compose?mode=all&f=INBOX&uid={orig}"))
m = re.search(r'name="cc" value="([^"]*)"', page.html)
check("reply all: everyone but you and the sender", m and "carol@example.org" in m.group(1) and "dave@example.org" in m.group(1) and "me@gmail.com" not in m.group(1) and "bob@" not in m.group(1), m and m.group(1))
page = seen(get(f"about:mail/compose?mode=forward&f=INBOX&uid={orig}"))
check("forward: Fwd: subject and the original inside, no recipient", 'value="Fwd: Lunch?"' in page.html and "Forwarded message" in page.html and "Are you free" in page.html and 'name="to" value=""' in page.html)
t = text_of(get("about:mail/compose").html)
check("compose page draws a form with a message box and Send", "To:" in t and "Subject:" in t and "[ Send ]" in t, t[:300])
res = post("about:mail/send", to="Bob <bob@example.org>, ann@example.org", cc="dave@example.org", bcc="secret@example.org", subject="Re: Lunch?", body="Yes!\r\nSee you.", in_reply_to="<orig-1@example.org>", references="<orig-1@example.org>")
sm = SRV.smtp[-1]
msg, from_addr, rcpts = sm.sent[0]
check("send: SSL SMTP to Gmail, signed in with the account", sm.host == "smtp.gmail.com" and sm.port == 465 and sm.creds == ("me@gmail.com", SRV.password) and not sm.tls)
check("send: every recipient incl. Bcc gets it, Bcc is not in the headers", sorted(rcpts) == ["ann@example.org", "bob@example.org", "dave@example.org", "secret@example.org"] and msg["Bcc"] is None and "secret@" not in msg.as_string())
check("send: headers and body", msg["From"] == "me@gmail.com" and msg["Subject"] == "Re: Lunch?" and msg["In-Reply-To"] == "<orig-1@example.org>" and msg.get_content().strip() == "Yes!\nSee you." and msg["Message-ID"] and msg["Date"])
check("send: redirects to the inbox with a confirmation", res.redirect == "about:mail" and "Sent to 4 recipients" in follow(res).html)
check("send (Gmail): not also appended to Sent (Gmail does that itself)", SRV.sent == [])
mail.SESSION.reset(); SRV.users.add("me@yahoo.com")
mail.SESSION.reset(); SRV.lines = [b'(\\HasNoChildren) "/" "INBOX"', b'(\\HasNoChildren \\Sent) "/" "Sent"']; SRV.folders["Sent"] = {}
follow(post("about:mail/login", address="me@yahoo.com", password=SRV.password))
post("about:mail/send", to="x@example.org", subject="s", body="b")
check("send (other providers): saved in Sent, STARTTLS-less SSL port 465 for Yahoo", SRV.sent and SRV.sent[0][0] == "Sent" and SRV.smtp[-1].port == 465)
mail.SESSION.reset(); SRV.users.add("me@icloud.com"); follow(post("about:mail/login", address="me@icloud.com", password=SRV.password))
post("about:mail/send", to="x@example.org", subject="s", body="b")
check("send (iCloud): STARTTLS on port 587", SRV.smtp[-1].port == 587 and SRV.smtp[-1].tls)
SRV.reset(); sign_in()
res = post("about:mail/send", to="not-an-address", subject="s", body="my careful text")
page = seen(follow(res))
check("send: a bad address is refused and the typed text is kept", "look like an email address" in page.html and "my careful text" in page.html and not SRV.smtp)
res = post("about:mail/send", to="", subject="s", body="b")
check("send: no recipient is refused", "at least one recipient" in follow(res).html)
res = post("about:mail/send", to="a@example.org", subject="Hi\r\nBcc: victim@example.org", body="b")
page = follow(res)
check("send: header injection through the subject is refused", not SRV.smtp or not any(sm.sent for sm in SRV.smtp), page.html[:200])
SRV.password, good = "changed", SRV.password
res = post("about:mail/send", to="a@example.org", subject="s", body="keep this text")
page = follow(res)
check("send: a refused SMTP login is explained, and the text is kept", "Not sent" in page.html and "refused the sign-in" in page.html and "keep this text" in page.html, page.html[-500:])
SRV.password = good

# ===================================================================== the connection, sign-out, environment, odd servers
SRV.reset(); mail.SESSION.reset(); SRV.add("INBOX", build("Hello")); sign_in()
n = len(SRV.connections); get("about:mail"); get("about:mail")
check("one connection is reused for many pages", len(SRV.connections) == n)
SRV.broken = list(SRV.connections)                                  # the network dropped every open connection
page = get("about:mail")
check("a dropped connection is re-made once, without asking you again", len(SRV.connections) == n + 1 and "Hello" in page.html, (len(SRV.connections), n, page.html[:200]))
mail.SESSION.last_used = 0.0; SRV.broken = list(SRV.connections)
page = get("about:mail")
check("a connection idle for a while is tested first, and replaced if dead", len(SRV.connections) == n + 2 and "Hello" in page.html)
nbefore = len(SRV.connections); mail.SESSION.last_used = 0.0
get("about:mail"); get("about:mail")
check("(and a healthy one is not replaced)", len(SRV.connections) == nbefore)
SRV.broken = list(SRV.connections)
res = post("about:mail/act", f="INBOX", uid=1, act="star")
check("an action on a dead connection is NOT silently repeated (it says so)", "Mail trouble" in res.html if not getattr(res, "redirect", None) else False, getattr(res, "redirect", ""))
sign_in()
res = get("about:mail/logout")
check("signing out forgets the account and the password", not mail.SESSION.signed_in and mail.SESSION.password == "" and "Signed out" in follow(res).html)
os.environ["TUIBROWSER_MAIL_USER"], os.environ["TUIBROWSER_MAIL_PASSWORD"] = "me@gmail.com", SRV.password
mail.SESSION.reset(); page = get("about:mail")
check("environment variables sign you in", mail.SESSION.signed_in and "Hello" in page.html)
os.environ["TUIBROWSER_MAIL_PASSWORD"] = "wrong"; mail.SESSION.reset(); page = get("about:mail")
check("...and a wrong one shows the form with the reason", not mail.SESSION.signed_in and "refused the sign-in" in page.html)
del os.environ["TUIBROWSER_MAIL_USER"], os.environ["TUIBROWSER_MAIL_PASSWORD"]
SRV.users.add("me@corp.example"); mail.SESSION.reset()
res = post("about:mail/login", address="me@corp.example", password=SRV.password, imap="mail.corp.example:1993", smtp="smtp.corp.example:587")
follow(res)
check("custom servers: host, port and STARTTLS from the form", mail.SESSION.imap_host == "mail.corp.example" and mail.SESSION.imap_port == 1993 and mail.SESSION.smtp_port == 587 and not mail.SESSION.smtp_ssl)
check("an unknown route is a page, not a crash", "no such mail page" in get("about:mail/nonsense").html)
check("a non-numeric uid is reported, not a crash", "Mail trouble" in get("about:mail/message?f=INBOX&uid=abc").html or "invalid literal" in get("about:mail/message?f=INBOX&uid=abc").html)

# ===================================================================== through the real router, and nothing leaks
with tempfile.TemporaryDirectory() as d:
    loader = router.Loader(router.Profile(d))
    mail.SESSION.reset()
    res = loader.load("about:mail")
    check("Loader.load('about:mail') reaches the mail module", "action=\"about:mail/login\"" in res.html)
    res = loader.load("about:mail/login", "POST", urllib.parse.urlencode({"address": "me@gmail.com", "password": SRV.password}).encode(), "application/x-www-form-urlencoded")
    check("Loader.load passes the POST method and body through", getattr(res, "redirect", None) == "about:mail" and mail.SESSION.signed_in)
    check("about: pages are not written to the history file", not any("about:mail" in h["url"] for h in loader.profile.history))
    loader.profile.visit("about:mail", "Mail")
    check("...even if asked", not any("mail" in h["url"] for h in loader.profile.history))
leaks = [i for i, h in enumerate(ALL_HTML) if SRV.password in h or "WRONG" in h]
check(f"the password appears on none of the {len(ALL_HTML)} pages shown", not leaks, leaks)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
