"""A browser for the terminal: address bar, history, clickable page, forms, JavaScript, localStorage.

    python main.py [address | file]

Standard library + the renderer (helper.py) + the JavaScript engine (jsengine.py). Pillow only for images."""
import os
import re
import sys
import base64
import textwrap
import time
import traceback
import urllib.parse
import urllib.request
from bisect import bisect_right
from collections import defaultdict

import helper
import jsengine
import router
import tui
from tui import LineEdit, cell_width, clip_text, pad_text, text_width

NOTSET = object()
CHROME = "\x1b[48;5;236m\x1b[38;5;252m"            # toolbar / status bar colours
CHROME_DIM = "\x1b[48;5;236m\x1b[38;5;242m"
FIELD_BG = "\x1b[48;5;238m\x1b[38;5;255m"
FIELD_FOCUS = "\x1b[48;5;24m\x1b[38;5;255m"
POPUP = "\x1b[48;5;238m\x1b[38;5;255m"
POPUP_SEL = "\x1b[48;5;33m\x1b[38;5;16m"
REVERSE = "\x1b[7m"
FOCUS = "\x1b[48;5;24m\x1b[38;5;255m"
FIND_MATCH = "\x1b[48;5;58m\x1b[38;5;230m"
FIND_CURRENT = "\x1b[48;5;220m\x1b[38;5;16m"
TEXT_KINDS = set(helper.TEXT_KINDS)


# The browser's own symbols. Set TUIBROWSER_ASCII=1 (or run `python main.py --ascii`) if your font lacks them.
ASCII = os.environ.get("TUIBROWSER_ASCII", "") not in ("", "0")
GLYPH = ({"back": "<", "fwd": ">", "reload": "R", "home": "H", "star": "*", "star_off": "+", "console": "!",
          "thumb": "#", "track": "|"} if ASCII else
         {"back": "◀", "fwd": "▶", "reload": "⟳", "home": "⌂", "star": "★", "star_off": "☆", "console": "▤",
          "thumb": "█", "track": "│"})


def _html_unescape(text):
    import html as _h
    return _h.unescape(text)


class _PageMode:
    """Tells the renderer to mark every control and link while a page is laid out for the browser."""
    _page_mode = True


# ------------------------------------------------------------------------------------------------ cells
def cells(line):
    """An ANSI string -> one [text, sgr] entry per screen column (the 2nd column of a wide character is [''])."""
    out, state = [], ""
    for m in helper.TOKEN_RE.finditer(line):
        t = m.group()
        if t[0] == "\x1b":
            if t.startswith("\x1b[") and t.endswith("m"):
                state = "" if t in ("\x1b[0m", "\x1b[m") else state + t
            continue
        if t < " ":
            t = " "
        w = cell_width(t)
        if w == 0:
            for e in reversed(out):
                if e[0] != "":
                    e[0] += t
                    break
            continue
        out.append([t, state])
        if w == 2:
            out.append(["", state])
    return out


def slice_cells(entries, start, width):
    part = [list(e) for e in entries[start:start + width]]
    if part and part[0][0] == "" and start > 0:
        part[0][0] = " "                                          # cut through a wide character
    if part and cell_width(part[-1][0][:1] or " ") == 2 and len(entries) > start + width - 1 and entries[start + width - 1][0] != "" and (start + width >= len(entries) or entries[start + width][0] == ""):
        part[-1][0] = " "
    while len(part) < width:
        part.append([" ", ""])
    return part


def compose(entries):
    out, cur = [], None
    for t, s in entries:
        if s != cur:
            out.append("\x1b[0m" + s)
            cur = s
        out.append(t)
    out.append("\x1b[0m")
    return "".join(out)


def put(rows, y, x, text, state, width=None):
    """Write plain text into the screen's entry rows (clipped)."""
    if not (0 <= y < len(rows)):
        return
    row = rows[y]
    col = x
    for ch in text:
        w = cell_width(ch)
        if w == 0:
            continue
        if col < 0 or col + w > len(row):
            col += w
            continue
        row[col] = [ch, state]
        if w == 2:
            row[col + 1] = ["", state]
        col += w
        if width is not None and col - x >= width:
            break


def fill(rows, y, x0, x1, state, ch=" "):
    if 0 <= y < len(rows):
        for x in range(max(x0, 0), min(x1, len(rows[y]))):
            rows[y][x] = [ch, state]


# ------------------------------------------------------------------------------------------------ a loaded page
class Region:
    __slots__ = ("row", "c0", "c1", "el", "kind")

    def __init__(self, row, c0, c1, el, kind):
        self.row, self.c0, self.c1, self.el, self.kind = row, c0, c1, el, kind


class Page:
    """One document: the parsed tree, its JavaScript, and the browser-side view state (scroll, focus, caret)."""

    def __init__(self, browser, res):
        self.browser = browser
        self.url = res.url
        self.res = res
        self.lines = []
        self.regions = defaultdict(list)
        self.focusables = []
        self.by_id = {}
        self.scroll_y = self.scroll_x = 0
        self.focus = None
        self.edit = None
        self.focus_value = None
        self.ta_scroll = 0
        self.errors = 0
        self.laid_out_for = None
        self.width = 0
        self.dirty = True
        parts = urllib.parse.urlsplit(res.url)
        m = re.search(r"<base\s[^>]*?href\s*=\s*[\"']?([^\"'>\s]+)", res.html[:200000], re.I)
        self.base = urllib.parse.urljoin(res.url, _html_unescape(m.group(1))) if m else None
        self.refresh = self._find_refresh(res)
        self.loaded_at = time.monotonic()
        browser.referer_url = res.url
        helper.STYLES.clear()
        helper.set_viewport(browser.cols - 1, browser.content_rows)        # @media (max-width...) is judged against this window
        helper.PAGE_URL = self.base or res.url
        helper.IMAGE_BASE_DIR = os.path.dirname(urllib.request.url2pathname(parts.path)) if parts.scheme == "file" and parts.path else os.getcwd()
        try:
            self.doc = helper.parse_html_to_terminal(res.html)
        except Exception as exc:                                          # a page the renderer can't handle
            helper.STYLES.clear()
            self.doc = helper.parse_html_to_terminal(router.error_page(res.url, f"The page could not be rendered: {exc}").html)
        jsengine._LOOP.reset()                                            # the previous page's timers die with it
        self.dom = jsengine.attach_dom(self.doc, helper, url=res.url, base_dir=helper.IMAGE_BASE_DIR,
                                       storage=browser.profile.local_storage(res.url),
                                       session_storage=browser.profile.session_storage(res.url),
                                       cookies=browser.loader.js_cookies, base=self.base,
                                       http=lambda u, m, b, h: browser.loader.request_text(u, m, b, h, referer=self.url))
        self.doc._js = self.dom
        self.doc._ready = True
        self._wire(browser)
        self.dom.start()

    @staticmethod
    def _find_refresh(res):
        """(seconds, address) from <meta http-equiv="refresh" content="5; url=...">, or None."""
        m = re.search(r"<meta[^>]+http-equiv\s*=\s*[\"']?refresh[\"']?[^>]*content\s*=\s*[\"']?\s*(\d+)\s*(?:[;,]\s*(?:url\s*=\s*)?['\"]?([^\"'>]*))?", res.html[:20000], re.I)
        if not m:
            return None
        target = _html_unescape((m.group(2) or "").strip().strip("'\""))
        return float(m.group(1)), urllib.parse.urljoin(res.url, target) if target else res.url

    @property
    def title(self):
        try:
            return str(self.doc.title or "").strip() or self.res.title or self.url
        except Exception:
            return self.res.title or self.url

    def _wire(self, b):
        d = self.dom
        d.on_alert = lambda msg: b.modal(Dialog("alert", msg))
        d.on_confirm = lambda msg: b.modal(Dialog("confirm", msg))
        d.on_prompt = lambda msg, default="": b.modal(Dialog("prompt", msg, default))
        d.on_navigate = lambda url: b.queue_nav(url)
        d.on_submit = lambda form, submitter: b.queue_submit(form, submitter)
        d.on_invalid = lambda el, msg: b.invalid(el, msg)
        d.on_console = self._console

    def _console(self, level, text):
        if level == "error":
            self.errors += 1

    # -- layout ---------------------------------------------------------------------------------------------
    def layout(self, cols, rows):
        helper.PAGE_URL = self.base or self.url
        self.browser.referer_url = self.url
        helper.set_viewport(cols, rows)
        helper._MARKING["form"] = _PageMode()
        del helper.RENDER_ERRORS[:]
        try:
            raw = str(self.doc)
        except Exception as exc:                                         # the renderer gave up on this page entirely
            raw = f"This page could not be drawn: {type(exc).__name__}: {exc}"
            self.dom.console.append(("error", raw))
            self.errors += 1
        finally:
            helper._MARKING["form"] = None
        for tag, msg in helper.RENDER_ERRORS[:20]:
            if ("warn", f"render <{tag}>: {msg}") not in self.dom.console:
                self.dom.console.append(("warn", f"render <{tag}>: {msg}"))
        self.lines = raw.split("\n")
        while len(self.lines) > 1 and not helper.visible(self.lines[-1]).strip():
            self.lines.pop()
        self.width = max((helper._display_width(helper.visible(l)) for l in self.lines), default=0)
        self.by_id = {id(el): el for el in self.doc.walk()}
        self._scan()
        self.laid_out_for = (cols, rows)
        self.dirty = False
        self.scroll_y = min(self.scroll_y, self.max_scroll(rows))
        if self.focus is not None and id(self.focus) not in self.by_id:
            self.focus, self.edit = None, None                           # the script removed the focused element

    def _scan(self):
        h = helper
        self.regions = defaultdict(list)
        self.by_id_regions = {}
        field_pos = []
        spans, open_spans = [], {}                                        # id -> [row, start col or None, lines open]
        for r, line in enumerate(self.lines):
            has = "\x1b]777;" in line
            if not has and not open_spans:
                continue
            col, last = 0, 0
            for m in h.MARK_RE.finditer(line):
                col += helper._display_width(helper.visible(line[last:m.start()]))
                last = m.end()
                kind, ident = m.group(1), int(m.group(2))
                if kind == "f":
                    field_pos.append((r, col, ident))
                elif kind == "s":
                    open_spans[ident] = [r, col, 0]
                elif ident in open_spans:
                    sr, sc, _ = open_spans.pop(ident)
                    if sr == r:
                        if col > sc:
                            spans.append((r, sc, col, ident))
                    else:
                        spans.append((r, self._first_col(line), col, ident))
            vis = helper.visible(line)
            end = helper._display_width(vis.rstrip())
            for ident, st in list(open_spans.items()):
                if st[0] == r:
                    spans.append((r, st[1], end, ident))
                else:
                    spans.append((r, self._first_col(line), end, ident))
                st[2] += 1
                if st[2] > 6:
                    del open_spans[ident]
        regs = []
        for r, c, ident in field_pos:
            el = self.by_id.get(ident)
            if el is None:
                continue
            w, hgt = self.field_size(el)
            regs.append(Region(r, c, c + w, el, "field"))
            for k in range(1, hgt):
                regs.append(Region(r + k, c, c + w, el, "field"))
        for r, c0, c1, ident in spans:
            el = self.by_id.get(ident)
            if el is not None and c1 > c0:
                regs.append(Region(r, c0, c1, el, "span"))
        for reg in regs:
            self.regions[reg.row].append(reg)
        order = {id(e): i for i, e in enumerate(self.doc.walk())}
        seen, foc = set(), []
        for reg in regs:
            tab_index = _tab_index(reg.el)
            if tab_index is not None and tab_index < 0:
                continue
            if ((reg.kind == "field" or isinstance(reg.el, h.a) or tab_index is not None)
                    and id(reg.el) not in seen):
                seen.add(id(reg.el))
                foc.append(reg.el)
                self.by_id_regions[id(reg.el)] = reg
        foc.sort(key=lambda e: (0, _tab_index(e), order.get(id(e), 0))
                 if (_tab_index(e) or 0) > 0 else (1, 0, order.get(id(e), 0)))
        self.focusables = foc

    @staticmethod
    def _first_col(line):
        vis = helper.visible(line)
        return helper._display_width(vis[:len(vis) - len(vis.lstrip())])

    @staticmethod
    def field_size(el):
        h = helper
        if isinstance(el, h.textarea):
            cols, rows = getattr(el, "_box", (30, 3))
            return cols + 2, rows + 2
        try:
            return max(h._display_width(h.visible(el._render())), 1), 1
        except Exception:
            return 8, 1


    def region_of(self, el):
        return self.by_id_regions.get(id(el))

    def hit(self, row, col):
        """The region under a page cell: fields win over links / labels."""
        best = None
        for reg in self.regions.get(row, ()):
            if reg.c0 <= col < reg.c1:
                if reg.kind == "field":
                    return reg
                best = best or reg
        return best

    def max_scroll(self, rows):
        return max(len(self.lines) - rows, 0)

    def find_text_row(self, el):
        """Row of an element, found by looking for its first words in the laid-out text (used for #anchors)."""
        text = " ".join(el.text_content().split())[:24] if hasattr(el, "text_content") else ""
        if not text:
            nxt = el
            while nxt is not None and not text:
                parent = nxt.parent
                if parent is None:
                    break
                sibs = parent.children
                i = sibs.index(nxt) if nxt in sibs else -1
                for s in sibs[i + 1:]:
                    text = " ".join((s.text_content() if hasattr(s, "text_content") else getattr(s, "text", "")).split())[:24]
                    if text:
                        break
                nxt = parent
        if not text:
            return None
        for r, line in enumerate(self.lines):
            if text in " ".join(helper.visible(line).split()):
                return r
        return None

    def anchor_row(self, fragment):
        fragment = urllib.parse.unquote(fragment)
        if not fragment or fragment.lower() == "top":
            return 0
        el = self.doc.getElementById(fragment)
        if el is None:
            for e in self.doc.walk():
                if e.tag == "a" and e.attributes.get("name") == fragment:
                    el = e
                    break
        return self.find_text_row(el) if el is not None else None


def _tab_index(el):
    value = str(getattr(el, "attributes", {}).get("tabindex", "")).strip()
    try:
        return int(value)
    except ValueError:
        return None


# ------------------------------------------------------------------------------------------------ small widgets
def window_start(text, pos, inner):
    """Index of the first character shown in a field `inner` cells wide so that the caret stays visible."""
    start = 0
    while start < pos and text_width(text[start:pos]) > inner - 1:
        start += 1
    return start


def index_at_width(text, offset):
    """Character index whose cell is `offset` cells from the start of `text`."""
    w = 0
    for i, ch in enumerate(text):
        w += cell_width(ch)
        if w > offset:
            return i
    return len(text)


def wrap_for_edit(text, cols):
    """[(index of first char in `text`, visible string)] for the wrapped lines of a textarea's value."""
    out, base = [], 0
    for raw in text.split("\n"):
        pos = 0
        for piece in helper.wrap_line(raw, cols) or [""]:
            vp = helper.visible(piece)
            j = raw.find(vp, pos) if vp else pos
            j = pos if j < 0 else j
            out.append((base + j, vp))
            pos = j + len(vp)
        base += len(raw) + 1
    return out or [(0, "")]


def caret_cell(pieces, pos):
    """(visual row, column) of text index `pos` among wrap_for_edit() pieces."""
    row = 0
    for i, (start, _) in enumerate(pieces):
        if start <= pos:
            row = i
    start, vp = pieces[row]
    return row, text_width(vp[:max(min(pos - start, len(vp)), 0)])


class Dialog:
    """alert / confirm / prompt from JavaScript, drawn over the page and answered with keys or clicks."""

    def __init__(self, kind, message, default="", secret=False):
        self.kind, self.message, self.secret = kind, str(message), secret
        self.edit = LineEdit(str(default or ""))
        self.edit.selected = kind == "prompt" and bool(default)          # typing replaces the default, like a browser
        self.result = NOTSET
        self.sel = 0
        self.hit = []                                                    # [(y, x0, x1, button index)]

    @property
    def buttons(self):
        return ["OK"] if self.kind == "alert" else ["OK", "Cancel"]

    def finish(self, ok):
        if self.kind == "alert":
            self.result = True
        elif self.kind == "confirm":
            self.result = bool(ok)
        else:
            self.result = self.edit.text if ok else None

    def key(self, k):
        if k == "enter":
            self.finish(self.sel == 0)
        elif k == "esc" or k == "ctrl+c":
            self.finish(False)
        elif k in ("tab", "shift+tab", "left", "right") and (self.kind != "prompt" or k in ("tab", "shift+tab")):
            self.sel = (self.sel + 1) % len(self.buttons)
        elif k == " " and self.kind != "prompt":
            self.finish(self.sel == 0)
        elif self.kind == "prompt":
            self.edit.key(k)

    def mouse(self, ev):
        _, action, x, y, button, _ = ev
        if action == "press" and button == "left":
            for hy, x0, x1, i in self.hit:
                if hy == y and x0 <= x < x1:
                    self.finish(i == 0)

    def paint(self, rows, W, H, origin=""):
        inner = max(min(W - 8, 64), 20)
        lines = []
        for para in self.message.split("\n") or [""]:
            lines += textwrap.wrap(para, inner) or [""]
        lines = lines[:max(H - 10, 3)]
        width = min(max(max(text_width(l) for l in lines), 24, sum(text_width(b) + 4 for b in self.buttons) + 2) + 4, W - 2)
        height = len(lines) + 4 + (2 if self.kind == "prompt" else 0)
        x0, y0 = (W - width) // 2, max((H - height) // 2, 1)
        title = {"alert": " Alert ", "confirm": " Confirm ", "prompt": " Prompt "}[self.kind]
        box = "\x1b[48;5;238m\x1b[38;5;255m"
        for y in range(height):
            fill(rows, y0 + y, x0, x0 + width, box)
        put(rows, y0, x0, "┌" + title + "─" * (width - 2 - text_width(title)) + "┐", box)
        put(rows, y0 + height - 1, x0, "└" + "─" * (width - 2) + "┘", box)
        for y in range(1, height - 1):
            put(rows, y0 + y, x0, "│", box)
            put(rows, y0 + y, x0 + width - 1, "│", box)
        for i, l in enumerate(lines):
            put(rows, y0 + 1 + i, x0 + 2, l, box)
        y = y0 + 1 + len(lines)
        cursor = None
        if self.kind == "prompt":
            y += 1
            fw = width - 6
            fill(rows, y, x0 + 2, x0 + 2 + fw, FIELD_FOCUS)
            start = window_start(self.edit.text, self.edit.pos, fw)
            shown = "*" * len(self.edit.text) if self.secret else self.edit.text
            put(rows, y, x0 + 3, clip_text(shown[start:], fw - 2), FIELD_FOCUS + (REVERSE if self.edit.selected else ""))
            cursor = (x0 + 3 + text_width(("*" * len(self.edit.text) if self.secret else self.edit.text)[start:self.edit.pos]), y)
            y += 1
        self.hit = []
        bx = x0 + width - 2 - sum(text_width(b) + 5 for b in self.buttons)
        y += 1
        for i, b in enumerate(self.buttons):
            label = f" {b} "
            st = POPUP_SEL if i == self.sel else "\x1b[48;5;240m\x1b[38;5;255m"
            put(rows, y, bx, "[" + label + "]", st)
            self.hit.append((y, bx, bx + text_width(label) + 2, i))
            bx += text_width(label) + 3
        return cursor


class Popup:
    """The open drop-down list of a <select>."""

    def __init__(self, el, items, sel, x, y, width, height):
        self.el, self.items, self.sel = el, items, sel
        self.x, self.y, self.w, self.h = x, y, width, height
        self.top = max(min(sel - height // 2, len(items) - height), 0)

    def clamp(self):
        self.sel = max(0, min(self.sel, len(self.items) - 1))
        if self.sel < self.top:
            self.top = self.sel
        elif self.sel >= self.top + self.h:
            self.top = self.sel - self.h + 1

    def item_at(self, x, y):
        if self.x <= x < self.x + self.w and self.y <= y < self.y + self.h:
            return self.top + (y - self.y)
        return None


# ------------------------------------------------------------------------------------------------ the browser
class Browser:
    def __init__(self, term, profile=None, start=None):
        self.term = term
        self.screen = tui.Screen(term)
        self.profile = profile or router.Profile()
        self.loader = router.Loader(self.profile)
        try:
            import cache, threading                                  # trim the video cache to its limits without delaying start-up
            threading.Thread(target=cache.prune, args=(self.profile,), daemon=True).start()
        except Exception:
            pass
        self.start_url = start
        self.cols, self.rows = term.size()
        self.page = None
        self.hist, self.hi = [], -1
        self.addr = LineEdit("")
        self.addr_focus = False
        self.sugg, self.sugg_i = [], -1
        self.status, self.status_until = "", 0.0
        self.hover = ""
        self.popup = None
        self.dialog = None
        self.overlay = None                       # full-screen image rows
        self.console_open, self.console_scroll = False, 0
        self.tb = {}
        self.addr_box = (0, 0)
        self.quit = False
        self.queue = []
        self.drag_bar = False
        self.need_draw = True
        self.cursor = None
        self.last_text = []
        self.player = None
        self.referer_url = ""
        self._last_progress = 0.0
        self._refreshes = 0
        self._auto_nav = False
        self.find_query = ""
        self.find_matches = []
        self.find_index = -1
        helper.ANSI_OK = True
        helper.FETCH_HOOK = lambda url, page_url, limit: self.loader.fetch_subresource(url, self.referer_url or page_url, limit)
        self.loader.progress = self.on_progress

    # ------------------------------------------------------------------------------------------ main loop
    def run(self):
        self.term.start()
        try:
            self.go(router.normalize_input(self.start_url) if self.start_url else "about:home")
            while not self.quit:
                self.step(self.poll_timeout())
        finally:
            if self.player is not None:
                self.player.close()
            self.loader.close()                                            # cookies are saved on the way out
            self.term.stop()

    def poll_timeout(self):
        return 0.03 if self.page and jsengine._LOOP.has_pending() else 0.25

    def step(self, timeout=0.05):
        if self.player is not None:
            return self.step_player()
        if self.need_draw:
            try:
                self.draw()
            except Exception as exc:
                self.need_draw = False                                    # don't retry the same failing frame forever
                self.log_error(exc)
                self.set_status(f"Draw error: {type(exc).__name__}: {exc}", 8)
        for ev in self.term.events(timeout):
            self.safe_handle(ev)
        self.tick()

    def tick(self):
        page = self.page
        if page is not None and not self.dialog:
            try:
                if page.dom.pump():
                    page.dirty = self.need_draw = True
            except Exception as exc:
                self.log_error(exc)
            if page.dom.url != page.url:
                self.sync_url(push=False)
            if page.refresh and time.monotonic() - page.loaded_at >= page.refresh[0]:
                delay, target = page.refresh
                page.refresh = None
                if self._refreshes < 5:                                   # <meta http-equiv=refresh>; capped so it can't loop forever
                    self._refreshes += 1
                    self._auto_nav = True
                    self.queue.append(("refresh", target, delay))
        self.process_queue()
        if self.status and self.status_until and time.time() > self.status_until:
            self.status, self.status_until, self.need_draw = "", 0.0, True

    def safe_handle(self, ev):
        try:
            self.handle_event(ev)
        except Exception as exc:                                         # a bug must never kill the browser
            self.log_error(exc)
            self.set_status(f"Internal error: {type(exc).__name__}: {exc}", 8)
        self.process_queue()

    def log_error(self, exc):
        try:
            with open(self.profile.dir / "error.log", "a", encoding="utf-8") as fh:
                fh.write(time.strftime("%F %T ") + "".join(traceback.format_exception(type(exc), exc, exc.__traceback__)) + "\n")
        except OSError:
            pass

    def set_status(self, text, seconds=4):
        self.status, self.status_until, self.need_draw = text, (time.time() + seconds if seconds else 0.0), True

    @property
    def content_rows(self):
        return max(self.rows - 2, 1)

    # ------------------------------------------------------------------------------------------ navigation
    def queue_nav(self, url):
        self.queue.append(("nav", url))

    def queue_submit(self, form, submitter):
        self.queue.append(("submit", form, submitter))

    def process_queue(self):
        guard = 0
        while self.queue and guard < 20:
            guard += 1
            item = self.queue.pop(0)
            page = self.page
            ref = router.strip_fragment(page.url) if page else None
            try:
                if item[0] == "nav":
                    self.go(item[1], referer=ref)
                elif item[0] == "refresh":
                    self.go(item[1], push=item[2] > 0, referer=ref)
                elif item[0] == "submit" and page is not None:
                    method, url, body, ctype = router.build_submission(page.url, item[1], item[2], base=page.base)
                    self.go(url, method, body, ctype, referer=ref)
            except Exception as exc:                                     # e.g. an upload whose file can't be read
                self.log_error(exc)
                self.set_status(f"{exc}", 8)

    def save_state(self):
        if self.page is not None and 0 <= self.hi < len(self.hist):
            self.hist[self.hi]["scroll"] = self.page.scroll_y

    def go(self, url, method="GET", body=None, ctype=None, push=True, scroll=None, referer=None):
        url = url.strip()
        if self._auto_nav:
            self._auto_nav = False
        else:
            self._refreshes = 0
        if url.lower().startswith("javascript:"):
            if self.page is not None:
                self.page.dom.run(urllib.parse.unquote(url[11:]))
                self.page.dirty = self.need_draw = True
            return
        self.save_state()
        self.blur_focus()
        self.popup = self.overlay = None
        self.set_status(f"Loading {url} ...", 0)
        self.addr.set(url)
        self.addr_focus = False
        self.draw()
        res = None
        frag = ""
        for _ in range(6):
            base, frag = urllib.parse.urldefrag(url)
            res = self.loader.load(base, method, body, ctype, referer)
            if res.redirect:
                url, method, body, ctype = res.redirect, "GET", None, None
                continue
            if res.auth is not None:                                     # 401: ask for a name and password, then retry
                if self.ask_credentials(base, res.auth):
                    continue
                res = router.error_page(base, "Sign-in was cancelled.", 401)
            break
        if res is None or res.redirect:
            res = router.error_page(url, "Too many redirects")
        try:
            self.open_resource(res, frag, push, scroll, method, body, ctype)
        except Exception as exc:                                         # a page must never take the browser down
            self.log_error(exc)
            self.open_resource(router.error_page(res.url, f"This page could not be displayed: {type(exc).__name__}: {exc}"),
                               "", push, None, "GET", None, None)

    def ask_credentials(self, url, realm):
        host = urllib.parse.urlsplit(url).netloc
        user = self.modal(Dialog("prompt", f"Sign in to {host}\n\"{realm}\"\n\nUser name:", ""))
        if user is None:
            return False
        password = self.modal(Dialog("prompt", f"Password for {user}:", "", secret=True))
        if password is None:
            return False
        token = base64.b64encode(f"{user}:{password}".encode()).decode()
        self.loader.credentials[router.Profile.origin(url)] = "Basic " + token
        return True

    def open_resource(self, res, frag, push, scroll, method, body, ctype):
        if self.page is not None:
            self.page.dom = self.page.dom                                # (old page is simply dropped)
        page = Page(self, res)
        final = res.url + ("#" + frag if frag else "")
        page.url = page.dom.url = final
        self.page = page
        self.find_query, self.find_matches, self.find_index = "", [], -1
        entry = {"url": final, "title": page.title, "scroll": 0, "method": method, "body": body, "ctype": ctype}
        if push or not self.hist:
            del self.hist[self.hi + 1:]
            self.hist.append(entry)
            self.hi = len(self.hist) - 1
        else:
            keep = self.hist[self.hi]
            keep.update(url=final, title=page.title)
        if not res.error:
            self.profile.visit(res.url, page.title)
        self.addr.set(final)
        self.addr_focus = False
        self.status, self.status_until = "", 0.0
        page.layout(self.cols - 1, self.content_rows)
        if scroll is not None:
            page.scroll_y = min(scroll, page.max_scroll(self.content_rows))
        elif frag:
            row = page.anchor_row(frag)
            if row is not None:
                page.scroll_y = min(row, page.max_scroll(self.content_rows))
        self.need_draw = True
        if res.auto_image:
            img = next((e for e in page.doc.walk() if isinstance(e, helper.img)), None)
            if img is not None:
                self.open_image(img)
        elif res.auto_media:
            el = next((e for e in page.doc.walk() if isinstance(e, helper.MediaElement)), None)
            if el is not None:
                self.open_media(el)

    def move_history(self, d):
        ni = self.hi + d
        if not (0 <= ni < len(self.hist)) or self.page is None:
            return
        self.save_state()
        e = self.hist[ni]
        page = self.page
        if e["method"] == "GET" and router.strip_fragment(e["url"]) == router.strip_fragment(page.url):
            self.hi = ni                                                  # only the #fragment differs: no reload
            page.url = page.dom.url = e["url"]
            self.addr.set(e["url"])
            row = page.anchor_row(urllib.parse.urldefrag(e["url"])[1])
            page.scroll_y = min(row if row is not None else e["scroll"], page.max_scroll(self.content_rows))
            self.need_draw = True
            return
        self.hi = ni
        self.go(e["url"], e["method"], e["body"], e["ctype"], push=False, scroll=e["scroll"])

    def back(self):
        self.move_history(-1)

    def forward(self):
        self.move_history(1)

    def reload(self):
        if self.page is None or self.hi < 0:
            return
        e = self.hist[self.hi]
        self.go(e["url"], e["method"], e["body"], e["ctype"], push=False, scroll=self.page.scroll_y)

    def home(self):
        self.go("about:home")

    def sync_url(self, push):
        """The page changed its own address (#fragment, history.pushState): follow it."""
        page = self.page
        new = page.dom.url
        if new == page.url:
            return
        self.save_state()
        if push:
            del self.hist[self.hi + 1:]
            self.hist.append({"url": new, "title": page.title, "scroll": 0, "method": "GET", "body": None, "ctype": None})
            self.hi = len(self.hist) - 1
        elif 0 <= self.hi < len(self.hist):
            self.hist[self.hi]["url"] = new
        same_doc = router.strip_fragment(new) == router.strip_fragment(page.url)
        page.url = new
        self.addr.set(new)
        if same_doc:
            row = page.anchor_row(urllib.parse.urldefrag(new)[1])
            if row is not None:
                page.scroll_y = min(row, page.max_scroll(self.content_rows))
        self.need_draw = True

    def toggle_bookmark(self):
        if self.page is None:
            return
        added = self.profile.toggle_bookmark(router.strip_fragment(self.page.url), self.page.title)
        self.set_status("Bookmark added" if added else "Bookmark removed")

    def open_find(self):
        if self.page is None:
            return
        self.blur_focus()
        query = self.modal(Dialog("prompt", "Find text on this page:", self.find_query))
        if query is not None:
            self.find(query)

    def find(self, query=None, direction=1, preserve_index=False):
        if self.page is None:
            return
        if query is not None:
            previous_index = self.find_index
            self.find_query = str(query)
            self.find_matches = []
            self.find_index = previous_index if preserve_index else -1
            if self.find_query:
                plain_lines = [helper.visible(line) for line in self.page.lines]
                text = "\n".join(plain_lines)
                pieces = re.split(r"(\s+)", self.find_query)
                pattern = re.compile("".join(r"\s+" if part.isspace() else re.escape(part)
                                             for part in pieces if part), re.IGNORECASE)
                line_starts = []
                offset = 0
                for line in plain_lines:
                    line_starts.append(offset)
                    offset += len(line) + 1
                for match in pattern.finditer(text):
                    spans = []
                    row = max(bisect_right(line_starts, match.start()) - 1, 0)
                    while row < len(plain_lines):
                        line = plain_lines[row]
                        start = line_starts[row]
                        end = start + len(line)
                        if start >= match.end():
                            break
                        left, right = max(match.start(), start), min(match.end(), end)
                        if left < right:
                            c0 = text_width(line[:left - start])
                            c1 = c0 + text_width(line[left - start:right - start])
                            spans.append((row, c0, c1))
                        row += 1
                    if spans:
                        self.find_matches.append(spans)
        if not self.find_matches:
            self.find_index = -1
            self.set_status(f"No matches for {self.find_query!r}" if self.find_query else "Find cleared.")
            return
        if self.find_index < 0:
            self.find_index = len(self.find_matches) - 1 if direction < 0 else 0
        elif direction:
            self.find_index = (self.find_index + direction) % len(self.find_matches)
        if not preserve_index:
            row, c0, c1 = self.find_matches[self.find_index][0]
            self.page.scroll_y = min(row, self.page.max_scroll(self.content_rows))
            if c0 < self.page.scroll_x:
                self.page.scroll_x = c0
            elif c1 > self.page.scroll_x + self.cols - 1:
                self.page.scroll_x = max(c1 - (self.cols - 1), 0)
        self.set_status(f"Match {self.find_index + 1} of {len(self.find_matches)}  (F3 next, Shift+F3 previous)")

    # ------------------------------------------------------------------------------------------ modal dialogs
    def modal(self, dlg):
        prev, self.dialog = self.dialog, dlg
        try:
            while dlg.result is NOTSET and not self.quit:
                self.draw()
                for ev in self.term.events(0.2):
                    self.safe_handle(ev)
        finally:
            self.dialog = prev
            self.need_draw = True
        if dlg.result is NOTSET:
            return None if dlg.kind == "prompt" else False
        return dlg.result

    def invalid(self, el, msg):
        self.focus_el(el)
        self.set_status(f"! {msg}", 6)

    # ------------------------------------------------------------------------------------------ focus & editing
    @staticmethod
    def is_text(el):
        h = helper
        return isinstance(el, h.textarea) or (isinstance(el, h.input_) and el.kind in TEXT_KINDS)

    def touch(self):
        if self.page:
            self.page.dirty = True
        self.need_draw = True

    def focus_el(self, el):
        page = self.page
        if page.focus is el:
            return
        self.blur_focus()
        page.focus = el
        page.dom.focus(el)
        if self.is_text(el):
            page.edit = LineEdit(el.value, multiline=isinstance(el, helper.textarea))
            page.focus_value = el.value
            page.ta_scroll = 0
        self.scroll_into_view(el)
        self.need_draw = True

    def blur_focus(self):
        page = self.page
        if page is None or page.focus is None:
            return
        el = page.focus
        try:
            if page.edit is not None and el.value != page.focus_value:
                page.dom.fire(el, "change")
            page.dom.blur(el)
        finally:
            page.focus, page.edit = None, None
            self.touch()

    def scroll_into_view(self, el):
        page = self.page
        reg = page.region_of(el)
        if reg is None:
            return
        rows = self.content_rows
        _, hgt = page.field_size(el) if not isinstance(el, helper.a) else (0, 1)
        if reg.row < page.scroll_y:
            page.scroll_y = max(reg.row - 1, 0)
        elif reg.row + hgt > page.scroll_y + rows:
            page.scroll_y = min(reg.row + hgt - rows + 1, page.max_scroll(rows))
        cw = self.cols - 1
        if reg.c1 > page.scroll_x + cw:
            page.scroll_x = max(reg.c1 - cw, 0)
        if reg.c0 < page.scroll_x:
            page.scroll_x = reg.c0

    def move_focus(self, d):
        page = self.page
        foc = page.focusables
        if not foc:
            return
        if page.focus in foc:
            i = (foc.index(page.focus) + d) % len(foc)
        elif d > 0:
            i = next((n for n, e in enumerate(foc) if page.region_of(e).row >= page.scroll_y), 0)
        else:
            i = next((n for n in range(len(foc) - 1, -1, -1) if page.region_of(foc[n]).row < page.scroll_y + self.content_rows), len(foc) - 1)
        self.focus_el(foc[i])

    def sync_edit(self):
        """A script may have changed the focused field's value (e.g. cleared it after submit): follow it."""
        page = self.page
        if page is not None and page.edit is not None and page.focus is not None and page.edit.text != page.focus.value:
            page.edit.set(page.focus.value)
            page.focus_value = page.focus.value

    def apply_edit(self):
        page = self.page
        el, ed = page.focus, page.edit
        text = ed.text
        if isinstance(el, helper.input_):
            text = text.replace("\n", " ")
            if el.kind == "number" and any(c not in "0123456789+-.eE" for c in text):
                ed.set(el.value)
                return
            limit = el.attributes.get("maxlength")
            if str(limit).isdigit():
                text = text[:int(limit)]
            if text != ed.text:
                ed.text, ed.pos = text, min(ed.pos, len(text))
        el.value = text
        page.dom.user_input(el, change=False)
        self.touch()

    def submit_implicit(self, el):
        page, dom, h = self.page, self.page.dom, helper
        if page.edit is not None and el.value != page.focus_value:
            page.focus_value = el.value
            dom.fire(el, "change")
        form = dom.form_of(el)
        if form is None:
            return
        for e in form.walk():
            if h._is_disabled(e):
                continue
            if (isinstance(e, h.button) and e.kind == "submit") or (isinstance(e, h.input_) and e.kind == "submit"):
                self.click_el(e)
                return
        if sum(1 for e in form.walk() if isinstance(e, h.input_) and e.kind in TEXT_KINDS) == 1:
            dom.submit(form, None)
            self.touch()

    def click_el(self, el):
        page = self.page
        page.dom.click(el)
        self.touch()
        if page.dom.url != page.url:
            self.sync_url(push=True)

    def activate(self, el, col=None, row=None):
        """What a click (or Enter / Space) on a control does."""
        h, page = helper, self.page
        if isinstance(el, h.label):
            ctl = page.dom.label_control(el)
            if ctl is not None:
                self.activate(ctl)
            return
        if isinstance(el, h.MediaElement):
            self.focus_el(el)
            self.open_media(el)
        elif isinstance(el, h.img):
            self.focus_el(el)
            self.open_image(el)
        elif isinstance(el, h.select):
            self.focus_el(el)
            self.open_select(el)
        elif self.is_text(el):
            self.focus_el(el)
            if col is not None:
                self.place_caret(el, col, row)
        elif (isinstance(el, (h.a, h.button, h.input_)) or
              (_tab_index(el) is not None and _tab_index(el) >= 0)):
            self.focus_el(el)
            self.click_el(el)
        self.need_draw = True

    def place_caret(self, el, col, row):
        page, ed = self.page, self.page.edit
        reg = page.region_of(el)
        if ed is None or reg is None:
            return
        if isinstance(el, helper.textarea):
            cols, _ = getattr(el, "_box", (30, 3))
            pieces = wrap_for_edit(ed.text, cols)
            vr = max(0, min(row - reg.row - 1 + page.ta_scroll, len(pieces) - 1))
            start, vp = pieces[vr]
            ed.pos = start + index_at_width(vp, col - reg.c0 - 1)
        else:
            inner = reg.c1 - reg.c0 - 2
            shown = "*" * len(ed.text) if getattr(el, "kind", "") == "password" else ed.text
            start = window_start(shown, ed.pos, inner)
            ed.pos = min(start + index_at_width(shown[start:], col - reg.c0 - 1), len(ed.text))
        ed.selected = False

    def open_select(self, el):
        page = self.page
        reg = page.region_of(el)
        items = [o.caption() for o in el.options()] or ["(no options)"]
        if reg is None:
            return
        sx, sy = reg.c0 - page.scroll_x, 1 + reg.row - page.scroll_y
        h = min(len(items), 8)
        w = max(max(text_width(i) for i in items) + 3, reg.c1 - reg.c0)
        y = sy + 1 if sy + 1 + h < self.rows - 1 else max(sy - h, 1)
        self.popup = Popup(el, items, el.index if 0 <= el.index < len(items) else 0, sx, y, min(w, self.cols - sx), h)

    def choose_option(self, i):
        pop, self.popup = self.popup, None
        el = pop.el
        opts = el.options()
        if 0 <= i < len(opts) and not opts[i].has_attr("disabled") and el.index != i:
            el.index = i
            self.page.dom.user_input(el)
        self.touch()

    # -- media ---------------------------------------------------------------------------------------------------------------
    def on_progress(self, label, done, total):
        """Called while a download runs: show how far it is, and let Esc cancel it."""
        now = time.monotonic()
        if now - self._last_progress < 0.1 and not (total and done >= total):
            return
        self._last_progress = now
        for ev in self.term.events(0):
            if ev == ("key", "esc") or ev == ("key", "ctrl+c") or ev == ("key", "q"):
                raise router.Cancelled()
            if ev[0] == "resize":
                self.cols, self.rows = self.term.size()
                self.screen.invalidate()
        amount = f"{done * 100 // total}%" if total else f"{done // 1024:,} KB"
        self.set_status(f"{label}: {amount}   (Esc cancels)", 0)
        self.draw()

    def open_media(self, el):
        page = self.page
        base = page.base or page.url
        choices = [(urllib.parse.urljoin(base, u), t) for u, t in el.sources()]
        if not choices:
            return self.set_status("This media element has no source to play.", 6)
        pick = next((c for c in choices if c[1].lower().startswith(("video/", "audio/")) or
                     os.path.splitext(urllib.parse.urlsplit(c[0]).path)[1].lower() in router.VIDEO_EXT | router.AUDIO_EXT), choices[0])
        self.play_url(pick[0], el._label(), el.kind)

    def play_live(self, url, title, info):
        """A live stream (or a very long video): ffmpeg shows it as it arrives, nothing is downloaded first."""
        import live
        import video
        width = min(max(self.cols, 40), 320)
        height = min(max((self.rows - 1) * 2, 20), 200)
        try:
            video.LiveSource.LOG_PATH = self.profile.dir / "live-debug.log"       # what went wrong, if it does
        except Exception:
            pass
        try:
            source = video.LiveSource(lambda notify: live.candidates(url, info, notify=notify), width, height)
            self.player = video.LivePlayer(source, title=title or info.get("title", ""), label=info.get("label", "LIVE"), ascii_ui=ASCII)
        except Exception as exc:
            return self.set_status(f"Can't play that: {exc}", 8)
        self.status = ""
        self.screen.invalidate()
        self.need_draw = True

    def play_url(self, url, title="", kind=None, **options):
        try:
            import video
        except Exception as exc:
            return self.set_status(f"Media playback is unavailable: {exc}", 8)
        try:
            import live
            info = live.lookup(url)
        except Exception:
            info = None
        if info and info.get("label") == "STREAM" and self.loader.cached_media(url):
            info = None                                                # already downloaded: the file can be skipped through
        if info:
            return self.play_live(url, title or info.get("title", ""), info)
        try:
            path = self.loader.fetch_media(url, kind or "video")
        except router.Cancelled:
            return self.set_status("Cancelled.")
        except Exception as exc:
            return self.set_status(f"Can't load that: {exc}", 8)
        try:
            self.player = video.Player(path, title=title, kind=video.kind_of(path) or kind, ascii_ui=ASCII, **options)
        except Exception as exc:
            return self.set_status(f"Can't play that: {exc}", 8)
        self.status = ""
        self.screen.invalidate()
        self.need_draw = True

    def step_player(self):
        p = self.player
        try:
            frame = p.render(self.cols, self.rows)
            if frame is not None:
                self.screen.paint(frame)
        except Exception as exc:
            self.log_error(exc)
            full = f"Playback error: {exc}"
            try:                                                      # the whole message, word-wrapped, in the F12 console
                self.page.dom.console.append(("error", full))
            except Exception:
                pass
            self.close_player(full if len(full) <= 100 else full[:96] + "... (F12 shows all of it)")
            return
        for ev in self.term.events(p.next_wake()):
            if ev[0] == "resize":
                self.cols, self.rows = self.term.size()
                self.screen.invalidate()
                p._sig = None
            elif ev == ("key", "ctrl+q"):
                self.quit = True
                return
            elif not p.handle(ev):
                self.close_player()
                return

    def close_player(self, message=""):
        if self.player is not None:
            self.player.close()
        self.player = None
        self.screen.invalidate()
        self.need_draw = True
        if message:
            self.set_status(message, 8)

    def open_gif(self, el):
        """An animated GIF plays like a video; returns False if the image isn't animated."""
        try:
            import video
            from PIL import Image
            import io
            helper.PAGE_URL = self.page.base or self.page.url
            data = helper._resource_bytes(str(el.attributes.get("src", "")))
            if data[:3] != b"GIF" or getattr(Image.open(io.BytesIO(data)), "n_frames", 1) < 2:
                return False
            self.player = video.Player("", title=el.attributes.get("alt") or "animation", kind="gif", source_bytes=data, ascii_ui=ASCII)
        except Exception:
            return False
        self.screen.invalidate()
        return True

    def open_image(self, el):
        if self.open_gif(el):
            return
        helper.PAGE_URL = self.page.base or self.page.url
        try:
            text = helper._image_screen(el, self.cols, self.rows)
        except Exception as exc:
            text = f"Can't show this image: {exc}\n" + " " * 0
        lines = text.split("\n")[:self.rows]
        rows = [slice_cells(cells(l), 0, self.cols) for l in lines]
        while len(rows) < self.rows:
            rows.append([[" ", ""] for _ in range(self.cols)])
        self.overlay = rows
        self.need_draw = True

    # ------------------------------------------------------------------------------------------ events
    def handle_event(self, ev):
        kind = ev[0]
        if self.player is not None:                                       # the player owns the screen while it runs
            if kind == "resize":
                self.cols, self.rows = self.term.size()
                self.screen.invalidate()
                self.player._sig = None
            elif not self.player.handle(ev):
                self.close_player()
            return
        if kind == "resize":
            self.cols, self.rows = self.term.size()
            self.screen.invalidate()
            self.touch()
        elif kind == "key":
            self.need_draw = True
            self.on_key(ev[1])
        elif kind == "mouse":
            self.on_mouse(ev)
        elif kind == "paste":
            self.need_draw = True
            self.on_paste(ev[1])

    def on_paste(self, text):
        if self.dialog is not None:
            if self.dialog.kind == "prompt":
                self.dialog.edit.insert(text.replace("\n", " "))
        elif self.addr_focus:
            self.addr.insert(text.replace("\n", " "))
            self.update_suggestions()
        elif self.page is not None and self.page.edit is not None:
            self.page.edit.insert(text if isinstance(self.page.focus, helper.textarea) else text.replace("\n", " "))
            self.apply_edit()

    def update_suggestions(self):
        self.sugg = self.profile.suggest(self.addr.text) if self.addr_focus and not self.addr.selected else []
        self.sugg_i = -1

    def on_key(self, k):
        if self.dialog is not None:
            self.dialog.key(k)
            return
        if self.overlay is not None:
            self.overlay = None
            return
        if self.console_open:
            if k in ("esc", "f12", "ctrl+j", "q"):
                self.console_open = False
            elif k in ("up", "down", "pgup", "pgdn", "home", "end"):
                step = {"up": 1, "down": -1, "pgup": self.rows - 3, "pgdn": -(self.rows - 3), "home": 10 ** 9, "end": -10 ** 9}[k]
                self.console_scroll = max(self.console_scroll + step, 0)
            return
        if self.popup is not None:
            self.popup_key(k)
            return
        if k in ("ctrl+q", "ctrl+c"):
            self.quit = True
            return
        if k in ("ctrl+l", "f6", "alt+d"):
            self.blur_focus()
            self.addr_focus = True
            self.addr.set(self.page.url if self.page else "")
            self.addr.selected = True
            return
        if k in ("f5", "ctrl+r"):
            return self.reload()
        if k == "alt+left":
            return self.back()
        if k == "alt+right":
            return self.forward()
        if k == "alt+home":
            return self.home()
        if k == "ctrl+d":
            return self.toggle_bookmark()
        if k in ("f12", "ctrl+j"):
            self.console_open, self.console_scroll = True, 0
            return
        if k == "ctrl+f":
            return self.open_find()
        if k in ("f3", "shift+f3") and self.find_query:
            return self.find(direction=-1 if k == "shift+f3" else 1)
        if self.addr_focus:
            return self.address_key(k)
        page = self.page
        if page is None:
            return
        el = page.focus
        if page.edit is not None:
            return self.text_key(k)
        if k == "tab":
            return self.move_focus(1)
        if k == "shift+tab":
            return self.move_focus(-1)
        if k == "esc":
            return self.blur_focus()
        if el is not None and k in ("enter", " "):
            return self.activate(el)
        if el is not None and isinstance(el, helper.input_) and el.kind == "radio" and k in ("up", "down", "left", "right"):
            group = page.dom.radio_group(el)
            if len(group) > 1:
                nxt = group[(group.index(el) + (1 if k in ("down", "right") else -1)) % len(group)]
                self.focus_el(nxt)
                self.click_el(nxt)
                return
        if el is not None and isinstance(el, helper.select) and k in ("down", "up"):
            return self.open_select(el)
        self.scroll_key(k)

    def scroll_key(self, k):
        page, rows = self.page, self.content_rows
        if k == "up":
            page.scroll_y -= 1
        elif k == "down":
            page.scroll_y += 1
        elif k in ("pgup", "shift+ "):
            page.scroll_y -= rows - 1
        elif k in ("pgdn", " "):
            page.scroll_y += rows - 1
        elif k == "home":
            page.scroll_y = 0
        elif k == "end":
            page.scroll_y = page.max_scroll(rows)
        elif k == "left":
            page.scroll_x -= 4
        elif k == "right":
            page.scroll_x += 4
        elif k == "backspace":
            return self.back()
        page.scroll_y = max(0, min(page.scroll_y, page.max_scroll(rows)))
        page.scroll_x = max(0, page.scroll_x)

    def text_key(self, k):
        self.sync_edit()
        page = self.page
        el = page.focus
        multi = isinstance(el, helper.textarea)
        if k == "esc":
            return self.blur_focus()
        if k == "tab":
            return self.move_focus(1)
        if k == "shift+tab":
            return self.move_focus(-1)
        if k in ("pgup", "pgdn"):
            return self.scroll_key(k)
        if k == "enter" and not multi:
            return self.submit_implicit(el)
        if k in ("up", "down") and not multi:
            return self.move_focus(1 if k == "down" else -1)
        res = page.edit.key(k)
        if res is None:
            if k in ("up", "down") and multi:
                return self.move_focus(1 if k == "down" else -1)
            return
        if res:
            self.apply_edit()
        self.need_draw = True

    def address_key(self, k):
        if k == "enter":
            target = router.normalize_input(self.addr.text)
            if self.sugg and self.sugg_i >= 0:
                target = self.sugg[self.sugg_i]["url"]
            self.addr_focus, self.sugg = False, []
            return self.go(target)
        if k == "esc":
            self.addr_focus, self.sugg = False, []
            self.addr.set(self.page.url if self.page else "")
            return
        if k == "tab":
            self.addr_focus, self.sugg = False, []
            return self.move_focus(1)
        if k in ("down", "up") and self.sugg:
            self.sugg_i = (self.sugg_i + (1 if k == "down" else -1)) % len(self.sugg)
            return
        if self.addr.key(k) is not None:
            self.update_suggestions()

    def popup_key(self, k):
        p = self.popup
        if k in ("esc", "tab"):
            self.popup = None
        elif k == "enter" or k == " ":
            self.choose_option(p.sel)
        else:
            moves = {"up": -1, "down": 1, "pgup": -p.h, "pgdn": p.h, "home": -10 ** 9, "end": 10 ** 9}
            if k in moves:
                p.sel += moves[k]
            elif len(k) == 1:
                n = len(p.items)
                for off in range(1, n + 1):
                    if p.items[(p.sel + off) % n].lower().startswith(k.lower()):
                        p.sel = (p.sel + off) % n
                        break
            p.clamp()

    def on_mouse(self, ev):
        _, action, x, y, button, mods = ev
        if self.dialog is not None:
            if action != "move":
                self.dialog.mouse(ev)
                self.need_draw = True
            return
        if self.overlay is not None:
            if action == "press":
                self.overlay, self.need_draw = None, True
            return
        if action == "wheel":
            self.wheel(button, "shift" in mods)
            return
        if action == "move":
            self.hover_at(x, y)
            return
        if action == "release":
            self.drag_bar = False
            return
        if action == "drag" and self.drag_bar and button == "left":
            return self.scrollbar_to(y)
        if action != "press" or button != "left":
            return
        self.need_draw = True
        if self.console_open:
            if y == 0 or y == self.rows - 1:
                self.console_open = False
            return
        if self.popup is not None:
            i = self.popup.item_at(x, y)
            if i is not None:
                return self.choose_option(i)
            self.popup = None
            if y > 0:
                pass
        if self.addr_focus and self.sugg:
            top = 1
            ax0, ax1 = self.addr_box
            if ax0 <= x < ax1 and top <= y < top + len(self.sugg):
                return self.go(self.sugg[y - top]["url"])
        if y == 0:
            return self.toolbar_click(x)
        self.addr_focus, self.sugg = False, []
        if y >= self.rows - 1 or self.page is None:
            return
        if x == self.cols - 1:
            self.drag_bar = True
            return self.scrollbar_to(y)
        page = self.page
        row, col = page.scroll_y + y - 1, page.scroll_x + x
        reg = page.hit(row, col)
        if reg is None:
            return self.blur_focus()
        self.activate(reg.el, col, row)

    def toolbar_click(self, x):
        for name, (x0, x1) in self.tb.items():
            if x0 <= x < x1:
                if name == "back":
                    self.back()
                elif name == "fwd":
                    self.forward()
                elif name == "reload":
                    self.reload()
                elif name == "home":
                    self.home()
                elif name == "star":
                    self.toggle_bookmark()
                elif name == "console":
                    self.console_open, self.console_scroll = True, 0
                return
        ax0, ax1 = self.addr_box
        if ax0 <= x < ax1:
            self.blur_focus()
            if not self.addr_focus:
                self.addr.set(self.page.url if self.page else "")
                self.addr.selected = True
            else:
                self.addr.selected = False
                self.addr.pos = min(index_at_width(self.addr.text[window_start(self.addr.text, self.addr.pos, ax1 - ax0):], x - ax0) + window_start(self.addr.text, self.addr.pos, ax1 - ax0), len(self.addr.text))
            self.addr_focus = True

    def wheel(self, direction, shift):
        self.need_draw = True
        if self.console_open:
            self.console_scroll = max(self.console_scroll + (3 if direction == "up" else -3), 0)
            return
        if self.popup is not None:
            self.popup.sel += -1 if direction == "up" else 1
            self.popup.clamp()
            return
        page = self.page
        if page is None:
            return
        if shift:
            page.scroll_x = max(page.scroll_x + (-6 if direction == "up" else 6), 0)
        else:
            page.scroll_y = max(0, min(page.scroll_y + (-3 if direction == "up" else 3), page.max_scroll(self.content_rows)))

    def scrollbar_to(self, y):
        page = self.page
        ch = self.content_rows
        frac = min(max((y - 1) / max(ch - 1, 1), 0), 1)
        page.scroll_y = int(round(frac * page.max_scroll(ch)))
        self.need_draw = True

    def hover_at(self, x, y):
        text = ""
        page = self.page
        if page is not None and 1 <= y < self.rows - 1 and x < self.cols - 1 and not self.dialog:
            reg = page.hit(page.scroll_y + y - 1, page.scroll_x + x)
            if reg is not None:
                el = reg.el
                if isinstance(el, helper.a):
                    text = urllib.parse.urljoin(page.base or page.url, str(el.attributes.get("href", "")))
                elif isinstance(el, helper.label):
                    text = "click to toggle"
        if text != self.hover:
            self.hover, self.need_draw = text, True

    # ------------------------------------------------------------------------------------------ drawing
    def draw(self):
        W, H = self.cols, self.rows
        rows = [[[" ", ""] for _ in range(W)] for _ in range(H)]
        self.cursor = None
        self.draw_page(rows)
        self.draw_toolbar(rows)
        if self.console_open:
            self.draw_console(rows)
        self.draw_suggestions(rows)
        self.draw_popup(rows)
        self.draw_status(rows)
        if self.overlay is not None:
            rows = [[list(e) for e in r] for r in self.overlay]
            self.cursor = None
        if self.dialog is not None:
            self.cursor = self.dialog.paint(rows, W, H)
        self.last_text = ["".join(t for t, _ in r) for r in rows]
        self.screen.paint([compose(r) for r in rows], self.cursor)
        self.need_draw = False

    def draw_page(self, rows):
        page = self.page
        if page is None:
            return
        cw, ch = self.cols - 1, self.content_rows
        if page.dirty or page.laid_out_for != (cw, ch):
            page.layout(cw, ch)
            if self.find_query:
                self.find(self.find_query, direction=0, preserve_index=True)
        page.scroll_x = max(0, min(page.scroll_x, max(page.width - cw, 0)))
        page.scroll_y = max(0, min(page.scroll_y, page.max_scroll(ch)))
        sx, sy = page.scroll_x, page.scroll_y
        find_by_row = defaultdict(list)
        for match_index, spans in enumerate(self.find_matches):
            for match_row, c0, c1 in spans:
                if sy <= match_row < sy + ch:
                    find_by_row[match_row].append((match_index, c0, c1))
        for i in range(ch):
            r = sy + i
            line = page.lines[r] if r < len(page.lines) else ""
            entries = slice_cells(cells(line), sx, cw)
            for match_index, c0, c1 in find_by_row.get(r, ()):
                state = FIND_CURRENT if match_index == self.find_index else FIND_MATCH
                for col in range(max(c0 - sx, 0), min(c1 - sx, cw)):
                    entries[col][1] = state
            rows[1 + i][:cw] = entries
        self.sync_edit()
        focus = page.focus
        if focus is not None and page.edit is None:
            for i in range(ch):
                for reg in page.regions.get(sy + i, ()):
                    if reg.el is focus:
                        for x in range(max(reg.c0 - sx, 0), min(reg.c1 - sx, cw)):
                            rows[1 + i][x][1] += FOCUS
        if focus is not None and page.edit is not None:
            self.draw_edit(rows, page, focus)
        total = len(page.lines)
        if total > ch:                                                   # scroll bar
            thumb = max(1, ch * ch // total)
            top = (ch - thumb) * sy // max(total - ch, 1)
            for i in range(ch):
                inside = top <= i < top + thumb
                rows[1 + i][cw] = [GLYPH["thumb"] if inside else GLYPH["track"], "\x1b[38;5;250m" if inside else "\x1b[38;5;240m"]

    def draw_edit(self, rows, page, el):
        reg = page.region_of(el)
        if reg is None:
            return
        sx, sy, ch = page.scroll_x, page.scroll_y, self.content_rows
        ed = page.edit
        if isinstance(el, helper.textarea):
            cols, nrows = getattr(el, "_box", (30, 3))
            pieces = wrap_for_edit(ed.text, cols)
            vr, vc = caret_cell(pieces, ed.pos)
            if vr < page.ta_scroll:
                page.ta_scroll = vr
            elif vr >= page.ta_scroll + nrows:
                page.ta_scroll = vr - nrows + 1
            for k in range(nrows):
                y = reg.row + 1 + k - sy
                if 0 <= y < ch:
                    fill(rows, 1 + y, reg.c0 + 1 - sx, reg.c0 + 1 + cols - sx, FIELD_FOCUS)
                    idx = page.ta_scroll + k
                    if idx < len(pieces):
                        put(rows, 1 + y, reg.c0 + 1 - sx, clip_text(pieces[idx][1], cols), FIELD_FOCUS)
            y = reg.row + 1 + vr - page.ta_scroll - sy
            if 0 <= y < ch:
                self.cursor = (reg.c0 + 1 + vc - sx, 1 + y)
            return
        y = reg.row - sy
        if not (0 <= y < ch):
            return
        inner = reg.c1 - reg.c0 - 2
        shown = "*" * len(ed.text) if el.kind == "password" else ed.text
        start = window_start(shown, ed.pos, inner)
        fill(rows, 1 + y, reg.c0 + 1 - sx, reg.c1 - 1 - sx, FIELD_FOCUS)
        put(rows, 1 + y, reg.c0 + 1 - sx, clip_text(shown[start:], inner), FIELD_FOCUS)
        self.cursor = (reg.c0 + 1 - sx + text_width(shown[start:ed.pos]), 1 + y)

    def draw_toolbar(self, rows):
        W = self.cols
        fill(rows, 0, 0, W, CHROME)
        page = self.page
        x, self.tb = 0, {}
        for name, sym, on in (("back", GLYPH["back"], self.hi > 0), ("fwd", GLYPH["fwd"], self.hi < len(self.hist) - 1),
                              ("reload", GLYPH["reload"], True), ("home", GLYPH["home"], True)):
            put(rows, 0, x, f" {sym} ", CHROME if on else CHROME_DIM)
            self.tb[name] = (x, x + 3)
            x += 3
        starred = page is not None and self.profile.is_bookmarked(router.strip_fragment(page.url))
        errs = page.errors if page else 0
        console = f" {GLYPH['console']}{errs} " if errs else f" {GLYPH['console']} "
        right = W - 3 - text_width(console)
        if right > x + 10:
            put(rows, 0, right, f" {GLYPH['star']} " if starred else f" {GLYPH['star_off']} ", "\x1b[48;5;236m\x1b[38;5;220m" if starred else CHROME)
            put(rows, 0, right + 3, console, "\x1b[48;5;236m\x1b[38;5;203m" if errs else CHROME_DIM)
            self.tb["star"] = (right, right + 3)
            self.tb["console"] = (right + 3, W)
        else:
            right = W
        ax0, ax1 = x + 1, right - 1
        self.addr_box = (ax0, ax1)
        width = max(ax1 - ax0, 1)
        state = FIELD_FOCUS if self.addr_focus else FIELD_BG
        fill(rows, 0, ax0, ax1, state)
        if self.addr_focus:
            text, pos = self.addr.text, self.addr.pos
            start = window_start(text, pos, width - 1)
            shown = clip_text(text[start:], width - 1)
            put(rows, 0, ax0, " " if False else shown, state)
            if self.addr.selected:
                for k in range(ax0, min(ax0 + text_width(shown), ax1)):
                    rows[0][k][1] = state + REVERSE
            self.cursor = (ax0 + text_width(text[start:pos]), 0)
        else:
            put(rows, 0, ax0, clip_text(self.addr.text, width), state)

    def draw_suggestions(self, rows):
        if not (self.addr_focus and self.sugg):
            return
        ax0, ax1 = self.addr_box
        for i, item in enumerate(self.sugg):
            label = f" {item.get('title') or item['url']}  -  {item['url']}"
            st = POPUP_SEL if i == self.sugg_i else POPUP
            fill(rows, 1 + i, ax0, ax1, st)
            put(rows, 1 + i, ax0, clip_text(label, ax1 - ax0), st)

    def draw_popup(self, rows):
        p = self.popup
        if p is None:
            return
        for i in range(p.h):
            idx = p.top + i
            if idx >= len(p.items):
                break
            st = POPUP_SEL if idx == p.sel else POPUP
            put(rows, p.y + i, p.x, pad_text(" " + p.items[idx], p.w), st)

    def draw_console(self, rows):
        W, H = self.cols, self.rows
        bg = "\x1b[48;5;234m\x1b[38;5;252m"
        for y in range(1, H - 1):
            fill(rows, y, 0, W, bg)
        entries = list(self.page.dom.console) if self.page else []
        put(rows, 1, 0, pad_text(f" JavaScript console ({len(entries)} messages)   Esc / F12 closes, arrows scroll", W), CHROME)
        colors = {"error": "\x1b[48;5;234m\x1b[38;5;203m", "warn": "\x1b[48;5;234m\x1b[38;5;221m", "info": "\x1b[48;5;234m\x1b[38;5;117m"}
        flat = []
        for level, text in entries:
            for n, part in enumerate(textwrap.wrap(str(text), max(W - 6, 10), replace_whitespace=False) or [""]):
                flat.append(((f"{level[:5]:>5} " if n == 0 else "      ") + part, colors.get(level, bg)))
        area = H - 3
        self.console_scroll = min(self.console_scroll, max(len(flat) - area, 0))
        end = len(flat) - self.console_scroll
        for i, (text, st) in enumerate(flat[max(end - area, 0):end]):
            put(rows, 2 + i, 0, clip_text(text, W), st)
        if not flat:
            put(rows, 2, 1, "(nothing logged yet: console.log() output and script errors appear here)", "\x1b[48;5;234m\x1b[38;5;242m")

    def draw_status(self, rows):
        W, H = self.cols, self.rows
        y = H - 1
        fill(rows, y, 0, W, CHROME)
        page = self.page
        left = self.status
        if not left and self.hover:
            left = self.hover
        if not left and page is not None and page.focus is not None:
            left = self.describe(page.focus)
        if not left and page is not None:
            left = page.title
        total = len(page.lines) if page else 0
        ch = self.content_rows
        if total <= ch:
            pos = "All"
        elif page.scroll_y == 0:
            pos = "Top"
        elif page.scroll_y >= total - ch:
            pos = "Bot"
        else:
            pos = f"{page.scroll_y * 100 // (total - ch)}%"
        right = f" {pos} "
        put(rows, y, 1, clip_text(left, W - text_width(right) - 3), CHROME)
        put(rows, y, W - text_width(right), right, CHROME_DIM)

    def describe(self, el):
        h = helper
        name = self.accessible_name(el)
        if isinstance(el, h.a):
            url = urllib.parse.urljoin(self.page.base or self.page.url, str(el.attributes.get("href", "")))
            return f"link: {name} — {url}" if name else url
        if isinstance(el, h.input_):
            return f"{el.kind} field {name}".strip() + ("  (Enter submits)" if el.kind in TEXT_KINDS else "")
        if isinstance(el, h.textarea):
            return "text area " + name
        if isinstance(el, h.select):
            return f"drop-down {name} (Enter opens)".strip()
        if isinstance(el, h.button):
            return "button: " + name
        if isinstance(el, h.MediaElement):
            return f"{el.kind}: {name} (Enter plays)"
        if isinstance(el, h.img):
            return f"image: {name} (Enter opens)"
        if name:
            role = el.attributes.get("role") or el.tag
            return f"{role}: {name}"
        return ""

    def accessible_name(self, el):
        h, attrs = helper, getattr(el, "attributes", {})
        page = self.page
        labelledby = str(attrs.get("aria-labelledby") or "").split()
        if page is not None and labelledby:
            names = []
            for ident in labelledby:
                target = page.doc.getElementById(ident)
                if target is not None:
                    text = " ".join(target.text_content().split())
                    if text:
                        names.append(text)
            if names:
                return " ".join(names)
        label = " ".join(str(attrs.get("aria-label") or "").split())
        if label:
            return label
        if page is not None and isinstance(el, (h.input_, h.select, h.textarea, h.button)):
            for candidate in page.doc.walk():
                if isinstance(candidate, h.label) and page.dom.label_control(candidate) is el:
                    text = candidate.caption()
                    if text:
                        return text
        title = " ".join(str(attrs.get("title") or "").split())
        if title:
            return title
        if isinstance(el, h.a):
            return " ".join(el.text_content().split())
        if isinstance(el, h.button):
            return el.caption()
        if isinstance(el, h.input_):
            if el.kind in ("submit", "reset", "button"):
                return el.caption()
        if isinstance(el, h.img):
            return " ".join(str(attrs.get("alt") or "").split())
        if isinstance(el, h.MediaElement):
            return el._label()
        if isinstance(el, (h.select, h.textarea)):
            return " ".join(el.text_content().split())
        return " ".join(str(attrs.get("placeholder") or attrs.get("name") or attrs.get("id") or "").split())
