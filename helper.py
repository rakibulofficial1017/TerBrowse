import base64
import functools
import io
import math
import re
import shutil
import sys
import os
import unicodedata
import urllib.parse
import urllib.request
from pathlib import Path
from html.parser import HTMLParser
import html as _html
import inspect as _inspect
import time as _time
import traceback as _traceback
# prompt_toolkit powers the interactive <form> fields. Rendering works without it;
# only form.fill() / HTML.interact() need it:   pip install prompt_toolkit
try:
    from prompt_toolkit import Application, PromptSession
    from prompt_toolkit.application import get_app
    from prompt_toolkit.completion import WordCompleter
    from prompt_toolkit.filters import Condition
    from prompt_toolkit.formatted_text import ANSI
    from prompt_toolkit.history import DummyHistory
    from prompt_toolkit.key_binding import KeyBindings, merge_key_bindings
    from prompt_toolkit.key_binding.bindings.focus import focus_next, focus_previous
    from prompt_toolkit.key_binding.defaults import load_key_bindings
    from prompt_toolkit.keys import Keys
    from prompt_toolkit.layout import (ConditionalContainer, Float, FloatContainer, FormattedTextControl, HSplit, Layout,
                                       VSplit, Window)
    from prompt_toolkit.layout.processors import AfterInput, ConditionalProcessor
    from prompt_toolkit.mouse_events import MouseEventType
    from prompt_toolkit.shortcuts import clear as pt_clear, print_formatted_text
    from prompt_toolkit.styles import Style
    from prompt_toolkit.validation import ValidationError, Validator
    from prompt_toolkit.widgets import Button, Checkbox, Frame, Label, RadioList, TextArea
    _HAS_PT = True
except ImportError:
    _HAS_PT = False

class _StyleSheet(dict):
    """STYLES: selector -> {property: value}. Counts its changes so the rule index knows when to rebuild."""
    version = 0

    def __setitem__(self, key, value):
        self.version += 1
        super().__setitem__(key, value)

    def __delitem__(self, key):
        self.version += 1
        super().__delitem__(key)

    def setdefault(self, key, default=None):
        if key not in self:
            self.version += 1
        return super().setdefault(key, default)

    def update(self, *args, **kw):
        self.version += 1
        super().update(*args, **kw)

    def pop(self, *args):
        self.version += 1
        return super().pop(*args)

    def popitem(self):
        self.version += 1
        return super().popitem()

    def clear(self):
        self.version += 1
        super().clear()


STYLES = _StyleSheet()
_STYLE_DEFER = [0]          # >0 while a page is being built: styles are computed once, afterwards, for the whole tree

KNOWN_COLORS = {
    "black": "#000000", "white": "#FFFFFF", "red": "#FF0000",
    "green": "#00FF00", "blue": "#0000FF", "yellow": "#FFFF00",
    "cyan": "#00FFFF", "magenta": "#FF00FF", "gray": "#808080",
    "lightgray": "#D3D3D3", "darkgray": "#A9A9A9", "lightred": "#FFA07A",
    "darkred": "#8B0000", "lightgreen": "#90EE90", "darkgreen": "#006400",
    "lightblue": "#ADD8E6", "darkblue": "#00008B", "lightyellow": "#FFFFE0",
    "darkyellow": "#FFD700", "lightcyan": "#E0FFFF", "darkcyan": "#008B8B",
    "lightmagenta": "#FF77FF", "darkmagenta": "#8B008B",
}

DECORATION_CODES = {
    "underline": 4, "strikethrough": 9, "overline": 53, "blink": 5,
    "reverse": 7, "conceal": 8, "fraktur": 20, "double-underline": 21,
}
WEIGHT_CODES = {"bold": 1, "dim": 2}
DECORATION_CODES["line-through"] = 9
KNOWN_COLORS.update({
    "orange": "#FFA500", "purple": "#800080", "pink": "#FFC0CB", "brown": "#A52A2A",
    "gold": "#FFD700", "teal": "#008080", "navy": "#000080", "silver": "#C0C0C0",
    "maroon": "#800000", "olive": "#808000", "lime": "#00FF00", "aqua": "#00FFFF",
    "fuchsia": "#FF00FF", "coral": "#FF7F50", "crimson": "#DC143C", "salmon": "#FA8072",
    "tomato": "#FF6347", "violet": "#EE82EE", "indigo": "#4B0082", "khaki": "#F0E68C",
    "orchid": "#DA70D6", "plum": "#DDA0DD", "tan": "#D2B48C", "beige": "#F5F5DC",
    "ivory": "#FFFFF0", "lavender": "#E6E6FA", "turquoise": "#40E0D0", "skyblue": "#87CEEB",
    "steelblue": "#4682B4", "slategray": "#708090", "dimgray": "#696969", "grey": "#808080",
    "lightgrey": "#D3D3D3", "darkgrey": "#A9A9A9", "whitesmoke": "#F5F5F5", "firebrick": "#B22222",
    "forestgreen": "#228B22", "seagreen": "#2E8B57", "royalblue": "#4169E1", "hotpink": "#FF69B4",
})
SELF_CLOSING_TAGS = {"br", "hr", "img", "input", "meta", "link"}
NON_INHERITED = {"width", "height", "align-items", "align-self", "justify-content", "display"}

ALIGN = {
    "start": "start", "flex-start": "start", "left": "start", "top": "start",
    "center": "center",
    "end": "end", "flex-end": "end", "right": "end", "bottom": "end",
    "stretch": "stretch", "normal": "stretch",
}

WIDTH, HEIGHT = shutil.get_terminal_size(fallback=(80, 24))
VIEWPORT_H = HEIGHT - 2          # leave safety margin for shell prompt

def set_viewport(cols, rows):
    """Lay pages out for a screen of cols x rows cells (the width is read when a page is rendered)."""
    global WIDTH, HEIGHT, VIEWPORT_H
    WIDTH, HEIGHT, VIEWPORT_H = max(int(cols), 20), max(int(rows), 3), max(int(rows), 3)
    div._inner_w = div._box_w = WIDTH
    div._inner_h = VIEWPORT_H


BULLETS = ("•", "◦", "▪")
HR_CHARS = {"thin": "─", "medium": "━", "thick": "█"}
SUPERSCRIPT = str.maketrans(
    "0123456789+-=()abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ",
    "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻᴬᴮᶜᴰᴱᶠᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾQᴿˢᵀᵁⱽᵂˣʸᶻ",
)

SUBSCRIPT = str.maketrans(
    "0123456789+-=()aehijklmnoprstuvx",
    "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ",
)

TEXT_TRANSFORMS = {"uppercase": str.upper, "lowercase": str.lower, "capitalize": str.title}

ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)")


# ---------------------------------------------------------------- platform
PLATFORM = os.name  # "nt" on Windows, "posix" on Linux/macOS


def _enable_windows_ansi():
    """Enable ANSI escape processing in Windows consoles (10+)."""
    if PLATFORM != "nt":
        return
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        # ENABLE_VIRTUAL_TERMINAL_PROCESSING = 0x0004
        # STD_OUTPUT_HANDLE = -11
        handle = kernel32.GetStdHandle(-11)
        mode = ctypes.c_uint32()
        if kernel32.GetConsoleMode(handle, ctypes.byref(mode)):
            kernel32.SetConsoleMode(handle, mode.value | 0x0004)
    except Exception:
        pass


def _supports_ansi() -> bool:
    """Best-effort: does stdout understand escape codes?"""
    if not sys.stdout.isatty():
        return False
    if PLATFORM == "nt":
        return bool(os.environ.get("WT_SESSION")
                    or os.environ.get("ANSICON")
                    or "TERM" in os.environ)
    return os.environ.get("TERM", "") not in ("", "dumb")


_enable_windows_ansi()
ANSI_OK = _supports_ansi()


# ------------------------------------------------------------ interaction
_INTERACTIVE = True


def _is_tty() -> bool:
    try:
        return sys.stdin.isatty() and sys.stdout.isatty()
    except Exception:
        return False


def set_interactive(flag: bool) -> None:
    """Turn prompting on or off. When off, forms just report their default values."""
    global _INTERACTIVE
    _INTERACTIVE = flag


def _display_width(s: str) -> int:
    """Visual width: East-Asian wide chars count as 2 columns."""
    w = 0
    for ch in s:
        if unicodedata.combining(ch):
            continue
        w += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
    return w


# ---------------------------------------------------------------- helpers
def visible(text: str) -> str:
    return ANSI_RE.sub("", text)


def visible_len(text: str) -> int:
    return len(visible(text))


def _fill_variables(styles):
    """Resolve var() in a computed style dict; declarations that can't be resolved or turn out invalid are dropped."""
    if not any(isinstance(v, str) and "var(" in v.lower() for v in styles.values()):
        return styles
    custom = {k: v for k, v in styles.items() if k.startswith("--") and isinstance(v, str)}
    for _ in range(4):                                       # custom properties may refer to each other
        changed = False
        for k, v in list(custom.items()):
            if "var(" in v.lower():
                new = _resolve_vars(v, custom)
                if new is not None and new != v:
                    custom[k], changed = new, True
        if not changed:
            break
    out = {}
    for k, v in styles.items():
        if isinstance(v, str) and not k.startswith("--") and "var(" in v.lower():
            v = _resolve_vars(v, custom)
            if v is None or not _valid_declaration(k, v):
                continue
        out[k] = v
    for k, v in custom.items():
        out[k] = v
    return out


def inherited_styles(parent) -> dict:
    if parent is None:
        return {}
    return {k: v for k, v in parent.styles.items() if k not in NON_INHERITED}


def indent_lines(text: str, prefix: str) -> str:
    return "\n".join(prefix + line for line in text.split("\n"))


def align_text(text: str, width: int, align: str = "left") -> str:
    gap = max(width - visible_len(text), 0)
    if align == "right":
        return " " * gap + text
    if align == "center":
        return " " * (gap // 2) + text + " " * (gap - gap // 2)
    return text + " " * gap


def _weight(value):
    value = str(value).strip().lower()
    if value in ("bold", "bolder", "600", "700", "800", "900"):
        return 1
    if value in ("dim", "lighter", "100", "200", "300"):
        return 2
    return None


def apply_styles(text: str, styles: dict) -> str:
    if not ANSI_OK:
        return text
    for prop, value in styles.items():
        try:
            if prop == "color":
                text = f"\033[38;2;{Text.parse_color(value)}m{text}\033[0m"
            elif prop == "background":
                text = f"\033[48;2;{Text.parse_color(value)}m{text}\033[0m"
            elif prop == "font-weight" and _weight(value):
                text = f"\033[{_weight(value)}m{text}\033[0m"
            elif prop == "font-style" and value in ("italic", "oblique"):
                text = f"\033[3m{text}\033[0m"
            elif prop == "text-decoration":
                for word in str(value).split():
                    if word in DECORATION_CODES:
                        text = f"\033[{DECORATION_CODES[word]}m{text}\033[0m"
        except ValueError:
            continue                          # unknown colour etc.: ignore the declaration, like a browser
    return text


TOKEN_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)|.", re.S)
SGR_RE = re.compile(r"\x1b\[[0-9;]*m")


def _sgr_state(state: str, chunk: str) -> str:
    for code in SGR_RE.findall(chunk):
        state = "" if code in ("\033[0m", "\033[m") else state + code
    return state


def _split_visible(text: str, k: int):
    count = pos = 0
    for m in TOKEN_RE.finditer(text):
        if not m.group().startswith("\x1b"):
            if count == k:
                break
            count += 1
        pos = m.end()
    return text[:pos], text[pos:]


def wrap_line(line: str, width: int) -> list[str]:
    if width < 1 or visible_len(line) <= width:
        return [line]
    if visible_len(line.rstrip(" ")) <= width:          # only trailing spaces overflow: nothing to wrap
        return [line.rstrip(" ")]
    out, cur, cur_w, state = [], "", 0, ""
    started = False                                      # becomes True after the first real word

    def new_line():
        nonlocal cur, cur_w
        out.append(cur + ("\033[0m" if state else ""))
        cur, cur_w = state, 0

    for index, word in enumerate(line.split(" ")):
        n = visible_len(word)
        if cur_w and cur_w + 1 + n > width:
            new_line()
        elif cur_w or (not started and index > 0):       # the second condition keeps leading spaces
            cur += " "
            cur_w += 1
        started = started or n > 0
        while n > width:
            head, word = _split_visible(word, width)
            cur += head
            state = _sgr_state(state, head)
            new_line()
            n = visible_len(word)
        cur += word
        cur_w += n
        state = _sgr_state(state, word)
    out.append(cur)
    return out


# ------------------------------------------------------------------- core
# ---------------------------------------------------------------- CSS selectors
# Supported: tag, *, #id, .class, [attr] [attr=v] [attr~=v] [attr^=v] [attr$=v] [attr*=v] [attr|=v],
# descendant ("form input") and child ("form > input") combinators, comma lists, and the
# pseudo-classes :first-child :last-child :only-child :empty :required :optional :disabled
# :enabled :checked :not(...). When several rules match, the more specific one wins, then the later one.
_ATTR_RE = re.compile(r'\[\s*([\w:-]+)\s*(?:([~|^$*]?=)\s*(?:"([^"]*)"|\'([^\']*)\'|([^\]\s]+))\s*)?\]')
_FORM_TAGS = ("input", "select", "textarea", "button")
_SEL_CACHE = {}


def _siblings(el):
    parent = el.parent
    return [c for c in parent.children if isinstance(c, Element)] if parent is not None else [el]


def _is_edge_child(el, last):
    parent = el.parent
    if parent is None:
        return True
    for c in (reversed(parent.children) if last else parent.children):
        if isinstance(c, Element):
            return c is el
    return True


def _position(el, of_type, from_end):
    """1-based place of `el` among its sibling elements (only those of its own tag if of_type), counted from the end if asked."""
    parent = el.parent
    if parent is None:
        return 1
    n = 0
    for c in (reversed(parent.children) if from_end else parent.children):
        if isinstance(c, Element) and (not of_type or c.tag == el.tag):
            n += 1
            if c is el:
                return n
    return 1


def _prev_element(el):
    parent = el.parent
    if parent is None:
        return None
    prev = None
    for c in parent.children:
        if c is el:
            return prev
        if isinstance(c, Element):
            prev = c
    return None


def _next_elements(el):
    parent = el.parent
    if parent is None:
        return []
    seen, out = False, []
    for c in parent.children:
        if seen and isinstance(c, Element):
            out.append(c)
        elif c is el:
            seen = True
    return out


def _descendants(el):
    for c in el.children:
        if isinstance(c, Element):
            yield c
            yield from _descendants(c)


def _nth_ok(pos, ab):
    a, b = ab
    if a == 0:
        return pos == b
    k, rem = divmod(pos - b, a)
    return rem == 0 and k >= 0


def _parse_nth(text):
    """'odd', 'even', '3', '2n+1', '-n+4' -> (a, b); an 'of S' tail is ignored."""
    t = re.split(r"\s+of\s+", text.strip().lower())[0].replace(" ", "")
    if t == "odd":
        return (2, 1)
    if t == "even":
        return (2, 0)
    m = re.fullmatch(r"([+-]?\d*)n([+-]\d+)?", t)
    if m:
        a = {"": 1, "+": 1, "-": -1}.get(m.group(1))
        return (int(m.group(1)) if a is None else a, int(m.group(2) or 0))
    if re.fullmatch(r"[+-]?\d+", t):
        return (0, int(t))
    return None


def _lang_of(el):
    while el is not None:
        value = el.attributes.get("lang") if hasattr(el, "attributes") else None
        if value:
            return str(value).lower()
        el = el.parent
    return ""


def _has_match(el, relatives):
    for rel, chain in relatives:
        if rel == ">":
            candidates = (c for c in el.children if isinstance(c, Element))
        elif rel == "+":
            candidates = _next_elements(el)[:1]
        elif rel == "~":
            candidates = _next_elements(el)
        else:
            candidates = _descendants(el)
        if any(_chain_matches(c, chain) for c in candidates):
            return True
    return False


_ANY_OF = lambda el, arg: any(_chain_matches(el, chain) for chain in arg)
_PSEUDO = {
    "first-child": lambda el, arg: _is_edge_child(el, False),
    "last-child": lambda el, arg: _is_edge_child(el, True),
    "only-child": lambda el, arg: _is_edge_child(el, False) and _is_edge_child(el, True),
    "first-of-type": lambda el, arg: _position(el, True, False) == 1,
    "last-of-type": lambda el, arg: _position(el, True, True) == 1,
    "only-of-type": lambda el, arg: _position(el, True, False) == 1 and _position(el, True, True) == 1,
    "nth-child": lambda el, arg: _nth_ok(_position(el, False, False), arg),
    "nth-last-child": lambda el, arg: _nth_ok(_position(el, False, True), arg),
    "nth-of-type": lambda el, arg: _nth_ok(_position(el, True, False), arg),
    "nth-last-of-type": lambda el, arg: _nth_ok(_position(el, True, True), arg),
    "empty": lambda el, arg: not any(isinstance(c, Element) or (getattr(c, "text", "") or "") for c in el.children),
    "required": lambda el, arg: el.tag in _FORM_TAGS and el.has_attr("required"),
    "optional": lambda el, arg: el.tag in _FORM_TAGS and not el.has_attr("required"),
    "disabled": lambda el, arg: el.tag in _FORM_TAGS and _is_disabled(el),
    "enabled": lambda el, arg: el.tag in _FORM_TAGS and not _is_disabled(el),
    "checked": lambda el, arg: (el.tag == "input" and el.has_attr("checked"))
                               or (el.tag == "option" and el.has_attr("selected")),
    "not": lambda el, arg: not _ANY_OF(el, arg),
    "is": _ANY_OF, "where": _ANY_OF, "matches": _ANY_OF, "-webkit-any": _ANY_OF, "-moz-any": _ANY_OF,
    "has": lambda el, arg: _has_match(el, arg),
    "lang": lambda el, arg: any(_lang_of(el) == l or _lang_of(el).startswith(l + "-") for l in arg),
    "root": lambda el, arg: el.tag == "html" or el.parent is None,
    "scope": lambda el, arg: el.tag == "html" or el.parent is None,
    "link": lambda el, arg: el.tag == "a" and el.has_attr("href"),
    "any-link": lambda el, arg: el.tag in ("a", "area") and el.has_attr("href"),
}
_LIST_PSEUDOS = {"not", "is", "where", "matches", "-webkit-any", "-moz-any"}
# Things that are never true in a page that has just loaded and is only being looked at (nothing hovered, focused or pressed).
_NEVER = {"hover", "focus", "focus-within", "focus-visible", "active", "visited", "target", "target-within", "playing", "paused",
          "fullscreen", "popover-open", "modal", "user-invalid", "user-valid", "current", "past", "future", "autofill",
          "-webkit-autofill", "indeterminate", "placeholder-shown", "defined-never"}

_IDENT = r"(?:\\[0-9a-fA-F]{1,6}[ \t\n]?|\\[^\n0-9a-fA-F]|[\w-]|[^\x00-\x7f])+"
_IDENT_RE = re.compile(_IDENT)
_ATTR_RE = re.compile(r'\[\s*([\w:.-]+)\s*(?:([~|^$*]?=)\s*(?:"([^"]*)"|\'([^\']*)\'|([^\]\s]+))\s*([iIsS])?\s*)?\]')
_FORM_TAGS = ("input", "select", "textarea", "button")
_SEL_CACHE = {}


def _unescape(ident):
    def one(m):
        code = m.group(1)
        if code is not None:
            try:
                return chr(int(code, 16))
            except (ValueError, OverflowError):
                return "\ufffd"
        return m.group(2)
    return re.sub(r"\\(?:([0-9a-fA-F]{1,6})[ \t\n]?|([^\n]))", one, ident)


def _split_list(text, sep=","):
    """Split on `sep` outside brackets, parentheses and quotes."""
    out, depth, quote, cur = [], 0, "", []
    for ch in text:
        if quote:
            if ch == quote:
                quote = ""
        elif ch in "\"'":
            quote = ch
        elif ch in "([":
            depth += 1
        elif ch in ")]":
            depth = max(depth - 1, 0)
        elif ch == sep and depth == 0:
            out.append("".join(cur))
            cur = []
            continue
        cur.append(ch)
    out.append("".join(cur))
    return out


def _tokenize_selector(text):
    """'ul > li a[href="x y"]' -> ['ul', '>', 'li', 'a[href="x y"]']"""
    tokens, cur, depth, quote = [], [], 0, ""
    for ch in text:
        if quote:
            cur.append(ch)
            if ch == quote:
                quote = ""
            continue
        if ch in "\"'":
            quote = ch
        elif ch in "([":
            depth += 1
        elif ch in ")]":
            depth = max(depth - 1, 0)
        elif depth == 0 and (ch.isspace() or ch in ">+~"):
            if cur:
                tokens.append("".join(cur))
                cur = []
            if ch in ">+~":
                tokens.append(ch)
            continue
        cur.append(ch)
    if cur:
        tokens.append("".join(cur))
    return tokens


def _matching(text, start, open_ch, close_ch):
    """Index of the bracket that closes the one at text[start], or -1."""
    depth, quote = 0, ""
    for i in range(start, len(text)):
        ch = text[i]
        if quote:
            if ch == quote and text[i - 1] != "\\":
                quote = ""
        elif ch in "\"'":
            quote = ch
        elif ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
    return -1


def _parse_complex(text):
    chain, comb = [], " "
    for token in _tokenize_selector(text.strip()):
        if token in (">", "+", "~"):
            comb = token
            continue
        comp = _parse_compound(token)
        if comp is None:
            return None
        chain.append((comb, comp))
        comb = " "
    return chain or None


def _parse_selector_list(text, forgiving):
    """[chain, ...] for a comma separated list. Parts using things that never match here (:hover...) are left out;
    with forgiving=False (:not) a part that can't be understood at all gives None."""
    chains = []
    for part in _split_list(text):
        chain = _parse_complex(part)
        if chain is None:
            if forgiving or _only_never(part):
                continue
            return None
        chains.append(chain)
    return chains


def _only_never(part):
    names = re.findall(r"(?<!:):([\w-]+)", part)
    return bool(names) and any(n.lower() in _NEVER for n in names)


def _parse_compound(token):
    m = re.compile(r"\*|" + _IDENT).match(token)
    comp = {"tag": None, "id": None, "classes": [], "attrs": [], "pseudos": []}
    i = 0
    if m and token[0] not in "#.[:":
        tag = m.group()
        comp["tag"] = None if tag == "*" else _unescape(tag).lower()
        i = m.end()
    n = len(token)
    while i < n:
        c = token[i]
        if c in "#.":
            m = _IDENT_RE.match(token, i + 1)
            if not m:
                return None
            if c == "#":
                comp["id"] = _unescape(m.group())
            else:
                comp["classes"].append(_unescape(m.group()))
            i = m.end()
        elif c == "[":
            end = _matching(token, i, "[", "]")
            am = _ATTR_RE.fullmatch(token[i:end + 1]) if end > 0 else None
            if not am:
                return None
            value = next((g for g in am.group(3, 4, 5) if g is not None), None)
            comp["attrs"].append((am.group(1).lower(), am.group(2), value, (am.group(6) or "").lower() == "i"))
            i = end + 1
        elif c == ":":
            if token.startswith("::", i):                # pseudo-elements (::before ...) have no element to style
                return None
            m = re.compile(r":(-?[\w-]+)").match(token, i)
            if not m:
                return None
            name, i, arg = m.group(1).lower(), m.end(), None
            if i < n and token[i] == "(":
                end = _matching(token, i, "(", ")")
                if end < 0:
                    return None
                arg, i = token[i + 1:end], end + 1
            if name in _NEVER:                            # never true here: the rule can't apply, so it is dropped
                return None
            if name not in _PSEUDO:
                return None
            if name in _LIST_PSEUDOS:
                if arg is None:
                    return None
                arg = _parse_selector_list(arg, forgiving=name != "not")
                if arg is None or (not arg and name != "not"):
                    return None
            elif name == "has":
                rels = []
                for part in _split_list(arg or ""):
                    part = part.strip()
                    rel = part[0] if part[:1] in (">", "+", "~") else " "
                    chain = _parse_complex(part[1:] if rel != " " else part)
                    if chain is None:
                        return None
                    rels.append((rel, chain))
                arg = rels
            elif name.startswith("nth-"):
                arg = _parse_nth(arg or "")
                if arg is None:
                    return None
            elif name == "lang":
                arg = [a.strip().strip("\"'").lower() for a in _split_list(arg or "")]
            comp["pseudos"].append((name, arg))
        else:
            return None
    return comp


def _parse_selector(part):
    """'form > input[type=text]' -> [(' ', compound), ('>', compound)], or None if unsupported."""
    if part in _SEL_CACHE:
        return _SEL_CACHE[part]
    try:
        chain = _parse_complex(part)
    except Exception:
        chain = None
    _SEL_CACHE[part] = chain or None
    return _SEL_CACHE[part]


@functools.lru_cache(maxsize=4096)
def _split_classes(value):
    return tuple(value.split())


def _match_compound(el, comp):
    if comp["tag"] and el.tag.lower() != comp["tag"]:
        return False
    if comp["id"] and el.attributes.get("id") != comp["id"]:
        return False
    if comp["classes"]:
        have = _split_classes(str(el.attributes.get("class") or ""))
        if any(c not in have for c in comp["classes"]):
            return False
    for name, op, value, fold in comp["attrs"]:
        if name not in el.attributes or el.attributes[name] is False:
            return False
        if op is None:
            continue
        actual = "" if el.attributes[name] in (None, True) else str(el.attributes[name])
        if fold:
            actual, value = actual.lower(), value.lower()
        ok = {"=": actual == value, "~=": value in actual.split(), "^=": bool(value) and actual.startswith(value),
              "$=": bool(value) and actual.endswith(value), "*=": bool(value) and value in actual,
              "|=": actual == value or actual.startswith(value + "-")}[op]
        if not ok:
            return False
    return all(_PSEUDO[name](el, arg) for name, arg in comp["pseudos"])


def _chain_matches(el, chain, idx=None):
    idx = len(chain) - 1 if idx is None else idx
    comb, comp = chain[idx]
    if not _match_compound(el, comp):
        return False
    if idx == 0:
        return True
    if comb == ">":
        return el.parent is not None and _chain_matches(el.parent, chain, idx - 1)
    if comb == "+":
        prev = _prev_element(el)
        return prev is not None and _chain_matches(prev, chain, idx - 1)
    if comb == "~":
        prev = _prev_element(el)
        while prev is not None:
            if _chain_matches(prev, chain, idx - 1):
                return True
            prev = _prev_element(prev)
        return False
    node = el.parent
    while node is not None:
        if _chain_matches(node, chain, idx - 1):
            return True
        node = node.parent
    return False


def _specificity(chain):
    ids = classes = tags = 0
    for _, comp in chain:
        ids += bool(comp["id"])
        classes += len(comp["classes"]) + len(comp["attrs"])
        tags += bool(comp["tag"])
        for name, arg in comp["pseudos"]:
            if name == "where":
                continue
            if name in _LIST_PSEUDOS or name == "has":
                chains = [c for _, c in arg] if name == "has" else arg
                best = max((_specificity(c) for c in chains), default=(0, 0, 0))
                ids, classes, tags = ids + best[0], classes + best[1], tags + best[2]
            else:
                classes += 1
    return (ids, classes, tags)


_TINY = {"0", "0px", "1px", "1", "0.1px", "0.01em", "0rem"}


def _display_none(node):
    """Not drawn: display: none, the hidden attribute, <noscript> (scripts run here), a closed <dialog>,
    and the 1px clipped boxes sites use for screen-reader-only text (.sr-only / .visually-hidden)."""
    if not isinstance(node, Element):
        return False
    st = node.styles
    if st.get("display") == "none" or node.tag in ("noscript", "template"):
        return True
    if node.tag == "dialog" and not node.has_attr("open"):
        return True
    if node.has_attr("hidden") and st.get("display") in (None, "", "block", "inline"):
        return True
    if (st.get("position") in ("absolute", "fixed") and str(st.get("width", "")).strip().lower() in _TINY
            and str(st.get("height", "")).strip().lower() in _TINY and st.get("overflow", "") in ("hidden", "clip")):
        return True
    return False


def _is_blockish(node):
    return isinstance(node, BlockElement) or (isinstance(node, Element) and node.styles.get("display") == "block")


# ======================================================================= DOM-style API
# Element and Text get the familiar browser methods: getElementsByClassName, closest, matches,
# classList, style.color = ..., dataset, textContent, appendChild/append/remove/..., cloneNode,
# insertAdjacentHTML, addEventListener / dispatchEvent / click(), console.log(...) and so on.
# Changes made through them restyle the page, and the interactive session (HTML.interact)
# redraws itself when a listener changes the page.
_DOM_VERSION = [0]      # bumped by every change made through the DOM methods
_SESSION = {}           # callbacks of the interactive session that is running (empty when there is none)
_REFRESH = object()     # what a session returns when the page changed under it and must be drawn again


class _Console:
    """console.log / info / warn / error. While a session owns the screen the messages are kept and
    printed when it ends; otherwise they print straight away (warn and error go to stderr)."""

    def __init__(self):
        self.history = []                    # [(level, text)] of everything logged so far
        self._pending = []

    def _write(self, level, text):
        stream = sys.stderr if level in ("warn", "error") else sys.stdout
        print(text if level in ("log", "info") else f"{level}: {text}", file=stream)

    def _log(self, level, args):
        text = " ".join(str(a) for a in args)
        self.history.append((level, text))
        if _SESSION:
            self._pending.append((level, text))
        else:
            self._write(level, text)

    def log(self, *args):   self._log("log", args)
    def info(self, *args):  self._log("info", args)
    def warn(self, *args):  self._log("warn", args)
    def error(self, *args): self._log("error", args)
    def debug(self, *args): self._log("log", args)

    def clear(self):
        self.history.clear()
        self._pending.clear()

    def flush(self):
        pending, self._pending = self._pending, []
        for level, text in pending:
            self._write(level, text)


console = _Console()


# ------------------------------------------------------------------------------ events
class Event:
    NONE, CAPTURING_PHASE, AT_TARGET, BUBBLING_PHASE = 0, 1, 2, 3

    def __init__(self, type, bubbles=False, cancelable=False, **extra):
        self.type, self.bubbles, self.cancelable = str(type), bubbles, cancelable
        self.target = self.currentTarget = None
        self.defaultPrevented, self.eventPhase = False, 0
        self.timeStamp = _time.time() * 1000
        self._stopped = self._stopped_now = False
        for key, value in extra.items():
            setattr(self, key, value)

    def preventDefault(self):
        if self.cancelable:
            self.defaultPrevented = True

    def stopPropagation(self):
        self._stopped = True

    def stopImmediatePropagation(self):
        self._stopped = self._stopped_now = True

    def composedPath(self):
        path, node = [], self.target
        while node is not None:
            path.append(node)
            node = node.parent
        return path

    def __repr__(self):
        return f"<{type(self).__name__} {self.type}>"


class CustomEvent(Event):
    def __init__(self, type, detail=None, **kw):
        super().__init__(type, **kw)
        self.detail = detail


class MouseEvent(Event):
    def __init__(self, type="click", **kw):
        kw.setdefault("bubbles", True)
        kw.setdefault("cancelable", True)
        super().__init__(type, **kw)


class KeyboardEvent(Event):
    def __init__(self, type="keydown", key="", **kw):
        kw.setdefault("bubbles", True)
        kw.setdefault("cancelable", True)
        super().__init__(type, **kw)
        self.key = key


class SubmitEvent(Event):
    def __init__(self, submitter=None, **kw):
        kw.setdefault("bubbles", True)
        kw.setdefault("cancelable", True)
        super().__init__("submit", **kw)
        self.submitter = submitter


def _call_handler(fn, event):
    """Call a listener as fn(event), or as fn() if it takes no arguments."""
    try:
        params = _inspect.signature(fn).parameters.values()
        takes_event = any(p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD, p.VAR_POSITIONAL) for p in params)
    except (TypeError, ValueError):
        takes_event = True
    return fn(event) if takes_event else fn()


# -------------------------------------------------------------- classList / style / dataset
class _ClassList:
    def __init__(self, el):
        self._el = el

    def _names(self):
        return str(self._el.attributes.get("class") or "").split()

    def _set(self, names):
        self._el.setAttribute("class", " ".join(names))

    @staticmethod
    def _check(name):
        name = str(name)
        if not name or re.search(r"\s", name):
            raise ValueError(f"invalid class name: {name!r}")
        return name

    def add(self, *names):
        current = self._names()
        for name in map(self._check, names):
            if name not in current:
                current.append(name)
        self._set(current)

    def remove(self, *names):
        gone = set(map(self._check, names))
        self._set([n for n in self._names() if n not in gone])

    def toggle(self, name, force=None):
        name = self._check(name)
        present = name in self._names()
        want = (not present) if force is None else bool(force)
        if want and not present:
            self.add(name)
        elif present and not want:
            self.remove(name)
        return want

    def contains(self, name):
        return str(name) in self._names()

    def replace(self, old, new):
        current = self._names()
        if old not in current:
            return False
        current[current.index(old)] = self._check(new)
        self._set(list(dict.fromkeys(current)))
        return True

    def item(self, index):
        names = self._names()
        return names[index] if 0 <= index < len(names) else None

    @property
    def length(self):
        return len(self._names())

    @property
    def value(self):
        return " ".join(self._names())

    def __len__(self):       return len(self._names())
    def __iter__(self):      return iter(self._names())
    def __contains__(self, name): return self.contains(name)
    def __repr__(self):      return f"classList({self.value!r})"


_CSS_ALIASES = {"background-color": "background"}      # this engine has a single `background` property


def _css_name(name):
    name = re.sub(r"([A-Z])", lambda m: "-" + m.group(1).lower(), str(name))
    return _CSS_ALIASES.get(name, name)


class _StyleProxy:
    """el.style.color = "red", el.style.backgroundColor = "#222", el.style.setProperty("width", "40")..."""

    def __init__(self, el):
        object.__setattr__(self, "_el", el)

    def _decl(self):
        decl = self._el.attributes.get("style")
        if not isinstance(decl, dict):
            decl = _parse_inline_style(decl) if isinstance(decl, str) else {}
            self._el.attributes["style"] = decl
        return decl

    def _write(self, key, value):
        decl = self._decl()
        if value is None or str(value) == "":
            decl.pop(key, None)
        else:
            decl[key] = str(value)
        self._el._changed()

    @property
    def cssText(self):
        return "; ".join(f"{k}: {v}" for k, v in self._decl().items())

    def getPropertyValue(self, name):
        return self._decl().get(_css_name(name), "")

    def setProperty(self, name, value, priority=""):
        self._write(_css_name(name), value)

    def removeProperty(self, name):
        old = self.getPropertyValue(name)
        self._write(_css_name(name), None)
        return old

    @property
    def length(self):
        return len(self._decl())

    def item(self, index):
        keys = list(self._decl())
        return keys[index] if 0 <= index < len(keys) else ""

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        return self.getPropertyValue(name)

    def __setattr__(self, name, value):
        if name == "cssText":
            self._el.attributes["style"] = _parse_inline_style(str(value))
            self._el._changed()
        else:
            self._write(_css_name(name), value)

    def __getitem__(self, name):    return self.getPropertyValue(name)
    def __setitem__(self, name, value): self._write(_css_name(name), value)
    def __delitem__(self, name):    self._write(_css_name(name), None)
    def __contains__(self, name):   return _css_name(name) in self._decl()
    def __iter__(self):             return iter(list(self._decl()))
    def __len__(self):              return len(self._decl())
    def __repr__(self):             return f"style({self.cssText!r})"


class _ComputedStyle:
    """getComputedStyle(el): the styles the element ends up with (read only)."""

    def __init__(self, styles):
        object.__setattr__(self, "_styles", dict(styles))

    def getPropertyValue(self, name):
        return str(self._styles.get(_css_name(name), ""))

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        return self.getPropertyValue(name)

    def __setattr__(self, name, value):
        raise AttributeError("getComputedStyle() results are read-only")

    def __getitem__(self, name):  return self.getPropertyValue(name)
    def __contains__(self, name): return _css_name(name) in self._styles
    def __iter__(self):           return iter(self._styles)
    def __len__(self):            return len(self._styles)
    def __repr__(self):           return f"computedStyle({self._styles!r})"


def getComputedStyle(el):
    return _ComputedStyle(el.styles)


class _Dataset:
    """el.dataset.userId  <->  the data-user-id attribute."""

    def __init__(self, el):
        object.__setattr__(self, "_el", el)

    @staticmethod
    def _attr(name):
        return "data-" + re.sub(r"([A-Z])", lambda m: "-" + m.group(1).lower(), str(name))

    def _names(self):
        return [re.sub(r"-([a-z])", lambda m: m.group(1).upper(), k[5:])
                for k in self._el.attributes if k.startswith("data-")]

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        return self._el.getAttribute(self._attr(name))

    def __setattr__(self, name, value):
        self._el.setAttribute(self._attr(name), value)

    def __delattr__(self, name):
        self._el.removeAttribute(self._attr(name))

    def __getitem__(self, name):    return getattr(self, name)
    def __setitem__(self, name, value): setattr(self, name, value)
    def __contains__(self, name):   return self._el.hasAttribute(self._attr(name))
    def __iter__(self):             return iter(self._names())
    def __len__(self):              return len(self._names())
    def get(self, name, default=None):
        value = getattr(self, name)
        return default if value is None else value
    def __repr__(self):             return f"dataset({ {n: getattr(self, n) for n in self._names()} })"


# ------------------------------------------------------------------------------ nodes
def _selector_chains(selector):
    return [c for part in _split_list(str(selector))
            if (c := _parse_selector(part)) is not None]


def _as_node(value):
    if isinstance(value, (Element, Text)):
        return value
    return Text(str(value))                   # strings (and anything else) become text, like the browser's append()


class _NodeMixin:
    """What Element and Text share: where they sit in the tree, and how to move them."""

    # -- identity -------------------------------------------------------
    @property
    def parentNode(self):
        return self.parent

    @property
    def parentElement(self):
        return self.parent if isinstance(self.parent, Element) else None

    @property
    def ownerDocument(self):
        node = self
        while node.parent is not None:
            node = node.parent
        return node if isinstance(node, HTML) else None

    @property
    def isConnected(self):
        return self.ownerDocument is not None

    # -- siblings -------------------------------------------------------
    def _sibling(self, step, elements_only):
        if self.parent is None:
            return None
        siblings = self.parent.children
        index = next(i for i, s in enumerate(siblings) if s is self) + step
        while 0 <= index < len(siblings):
            if not elements_only or isinstance(siblings[index], Element):
                return siblings[index]
            index += step
        return None

    @property
    def nextSibling(self):            return self._sibling(1, False)
    @property
    def previousSibling(self):        return self._sibling(-1, False)
    @property
    def nextElementSibling(self):     return self._sibling(1, True)
    @property
    def previousElementSibling(self): return self._sibling(-1, True)

    # -- change tracking ------------------------------------------------
    def _changed(self):
        """Something about this node changed: restyle around it and tell any running session."""
        _DOM_VERSION[0] += 1
        anchor = self.parent if self.parent is not None else self
        anchor._compute_styles()

    # -- moving ---------------------------------------------------------
    def _detach(self):
        parent = self.parent
        if parent is not None:
            parent.children = [c for c in parent.children if c is not self]
            self.parent = None
        return parent

    def remove(self):
        parent = self._detach()
        if parent is not None:
            parent._changed()

    def before(self, *nodes):
        if self.parent is not None:
            self.parent._insert_before(list(map(_as_node, nodes)), self)

    def after(self, *nodes):
        if self.parent is not None:
            following = self.nextSibling
            self.parent._insert_before(list(map(_as_node, nodes)), following)

    def replaceWith(self, *nodes):
        parent = self.parent
        if parent is None:
            return
        parent._insert_before(list(map(_as_node, nodes)), self)
        self.remove()


class _TextMixin(_NodeMixin):
    nodeType = 3
    nodeName = "#text"

    @property
    def data(self):
        return self.text

    @data.setter
    def data(self, value):
        self.text = str(value)
        self._changed()

    nodeValue = data
    textContent = data

    @property
    def length(self):
        return len(self.text)

    def cloneNode(self, deep=False):
        return Text(self.text)

    def hasChildNodes(self):
        return False


# ---------------------------------------------------------------------- reflected attributes
def _reflect(attr, default=""):
    def get(self):
        value = self.attributes.get(attr)
        return default if value in (None, True, False) else str(value)

    def set_(self, value):
        self.setAttribute(attr, value)
    return property(get, set_)


def _reflect_bool(attr):
    def get(self):
        return self.has_attr(attr)

    def set_(self, value):
        self.toggleAttribute(attr, bool(value))
    return property(get, set_)


def _event_property(name):
    def get(self):
        return (self._handlers or {}).get(name)

    def set_(self, fn):
        handlers = self.__dict__.setdefault("_handlers", {})
        if fn is None:
            handlers.pop(name, None)
        else:
            handlers[name] = fn
    return property(get, set_)


class _DOMMixin(_NodeMixin):
    nodeType = 1
    _listeners = None            # {event type: [(listener, capture, once)]}
    _handlers = None             # {event type: fn}  (the el.onclick = fn style)

    # -- names ----------------------------------------------------------
    @property
    def tagName(self):
        return self.tag.upper()

    @property
    def nodeName(self):
        return self.tag.upper()

    # -- tree -----------------------------------------------------------
    @property
    def childNodes(self):
        return list(self.children)

    @property
    def childElementCount(self):
        return sum(isinstance(c, Element) for c in self.children)

    @property
    def firstChild(self):
        return self.children[0] if self.children else None

    @property
    def lastChild(self):
        return self.children[-1] if self.children else None

    @property
    def firstElementChild(self):
        return next((c for c in self.children if isinstance(c, Element)), None)

    @property
    def lastElementChild(self):
        return next((c for c in reversed(self.children) if isinstance(c, Element)), None)

    def hasChildNodes(self):
        return bool(self.children)

    def contains(self, other):
        node = other
        while node is not None:
            if node is self:
                return True
            node = node.parent
        return False

    # -- finding things ---------------------------------------------------
    def getElementsByClassName(self, names):
        wanted = str(names).split()
        return [el for el in self.walk()
                if wanted and all(w in str(el.attributes.get("class") or "").split() for w in wanted)]

    def getElementsByTagName(self, tag):
        tag = str(tag).lower()
        return [el for el in self.walk() if tag == "*" or el.tag.lower() == tag]

    def getElementsByName(self, name):
        return [el for el in self.walk() if el.attributes.get("name") == name]

    def matches(self, selector):
        return any(_chain_matches(self, chain) for chain in _selector_chains(selector))

    def closest(self, selector):
        node = self
        while isinstance(node, Element):
            if node.matches(selector):
                return node
            node = node.parent
        return None

    # -- attributes -------------------------------------------------------
    def getAttribute(self, name):
        name = str(name).lower()
        if name == "for" and "for_" in self.attributes:
            name = "for_"
        value = self.attributes.get(name)
        if name not in self.attributes or value is False:
            return None
        if isinstance(value, dict):
            return "; ".join(f"{k}: {v}" for k, v in value.items())
        return "" if value in (None, True) else str(value)

    def hasAttribute(self, name):
        return self.getAttribute(name) is not None

    def getAttributeNames(self):
        return [k for k in self.attributes if self.attributes[k] is not False]

    def hasAttributes(self):
        return bool(self.getAttributeNames())

    def setAttribute(self, name, value):
        name = str(name).lower()
        if name == "for_":
            name = "for"
        self.attributes[name] = _parse_inline_style(value) if name == "style" else str(value)
        self._attribute_changed(name)
        self._changed()

    def removeAttribute(self, name):
        name = str(name).lower()
        if self.attributes.pop(name, None) is not None or name == "for":
            self._attribute_changed(name)
            self._changed()

    def toggleAttribute(self, name, force=None):
        present = self.hasAttribute(name)
        want = (not present) if force is None else bool(force)
        if want and not present:
            self.setAttribute(name, "")
        elif present and not want:
            self.removeAttribute(name)
        return want

    def _attribute_changed(self, name):
        """Hook for elements that react to an attribute (a <link> loading its stylesheet...)."""

    id = _reflect("id")
    name = _reflect("name")
    href = _reflect("href")
    src = _reflect("src")
    alt = _reflect("alt")
    placeholder = _reflect("placeholder")
    title = _reflect("title")
    htmlFor = _reflect("for")
    disabled = _reflect_bool("disabled")
    required = _reflect_bool("required")
    readOnly = _reflect_bool("readonly")
    hidden = _reflect_bool("hidden")

    @property
    def className(self):
        return str(self.attributes.get("class") or "")

    @className.setter
    def className(self, value):
        self.setAttribute("class", value)

    @property
    def classList(self):
        return _ClassList(self)

    @property
    def style(self):
        return _StyleProxy(self)

    @style.setter
    def style(self, value):
        self.attributes["style"] = value if isinstance(value, dict) else _parse_inline_style(str(value))
        self._changed()

    @property
    def dataset(self):
        return _Dataset(self)

    # -- content ----------------------------------------------------------
    @property
    def textContent(self):
        return self.text_content()

    @textContent.setter
    def textContent(self, value):
        self._replace_children([Text(str(value))] if str(value) != "" else [])

    @property
    def outerHTML(self):
        return self._serialize_child(self)

    def insertAdjacentHTML(self, position, html):
        self._insert_adjacent(position, _parse_html_fragment(str(html)))

    def insertAdjacentText(self, position, text):
        self._insert_adjacent(position, [Text(str(text))])

    def insertAdjacentElement(self, position, element):
        self._insert_adjacent(position, [element])
        return element

    def _insert_adjacent(self, position, nodes):
        position = str(position).lower()
        if position == "afterbegin":
            self._insert_before(nodes, self.firstChild)
        elif position == "beforeend":
            self._insert_before(nodes, None)
        elif position == "beforebegin" and self.parent is not None:
            self.parent._insert_before(nodes, self)
        elif position == "afterend" and self.parent is not None:
            self.parent._insert_before(nodes, self.nextSibling)
        else:
            raise ValueError(f"bad position: {position!r}")

    # -- changing the tree -------------------------------------------------
    def _insert_before(self, nodes, ref):
        """Insert `nodes` before child `ref` (or at the end when ref is None), moving them if needed."""
        for node in nodes:
            if isinstance(node, Element) and node.contains(self):
                raise ValueError("a node can't be inserted into itself or its own descendants")
        for node in nodes:
            node._detach()
        if ref is None:
            index = len(self.children)
        else:
            index = next((i for i, c in enumerate(self.children) if c is ref), None)
            if index is None:
                raise ValueError("the reference node is not a child of this node")
        for offset, node in enumerate(nodes):
            self.children.insert(index + offset, node)
            node.parent = self
        self._changed()

    def appendChild(self, node):
        self._insert_before([_as_node(node)], None)
        return node

    def append(self, *nodes):
        self._insert_before([_as_node(n) for n in nodes], None)

    def prepend(self, *nodes):
        self._insert_before([_as_node(n) for n in nodes], self.firstChild)

    def insertBefore(self, new, ref):
        self._insert_before([_as_node(new)], ref)
        return new

    def removeChild(self, node):
        if not any(c is node for c in self.children):
            raise ValueError("the node is not a child of this node")
        node.remove()
        return node

    def replaceChild(self, new, old):
        if not any(c is old for c in self.children):
            raise ValueError("the node to replace is not a child of this node")
        self._insert_before([_as_node(new)], old)
        old.remove()
        return old

    def replaceChildren(self, *nodes):
        self._replace_children([_as_node(n) for n in nodes])

    def cloneNode(self, deep=False):
        attrs = {k: (dict(v) if isinstance(v, dict) else v) for k, v in self.attributes.items()}
        clashing = {k: attrs.pop(k) for k in ("self", "parent", "children") if k in attrs}      # see _node_to_element
        clone = type(self)(**attrs)
        clone.attributes.update(clashing)
        if self.tag != type(self).tag:
            clone.tag = self.tag
        if deep:
            for child in self.children:
                clone.add(child.cloneNode(True))
        clone._compute_styles()
        return clone

    # -- events -------------------------------------------------------------
    def addEventListener(self, type, listener, options=False):
        capture = options if isinstance(options, bool) else bool(options.get("capture", False))
        once = isinstance(options, dict) and bool(options.get("once", False))
        listeners = self.__dict__.setdefault("_listeners", {}).setdefault(str(type), [])
        if not any(l is listener and c == capture for l, c, _ in listeners):
            listeners.append((listener, capture, once))

    def removeEventListener(self, type, listener, options=False):
        capture = options if isinstance(options, bool) else bool(options.get("capture", False))
        listeners = (self._listeners or {}).get(str(type), [])
        listeners[:] = [(l, c, o) for l, c, o in listeners if not (l is listener and c == capture)]

    def _invoke(self, event, phase):
        """Run this node's listeners for one phase: "capture", "target" or "bubble"."""
        event.currentTarget = self
        calls = []
        if phase != "capture" and (self._handlers or {}).get(event.type):
            calls.append((self._handlers[event.type], False))
        for listener, capture, once in list((self._listeners or {}).get(event.type, [])):
            if phase == "target" or (phase == "capture") == capture:
                calls.append((listener, once))
        for listener, once in calls:
            if once:
                self.removeEventListener(event.type, listener, phase == "capture")
            try:
                _call_handler(listener, event)
            except Exception:
                console.error(f"in a {event.type!r} listener:\n{_traceback.format_exc()}")
            if event._stopped_now:
                break

    def dispatchEvent(self, event):
        """Run capture listeners from the top of the page down, then the target's, then bubble back up.
        Returns False if a listener called preventDefault()."""
        event.target = self
        path, node = [], self.parent
        while node is not None:
            path.append(node)
            node = node.parent
        event.eventPhase = Event.CAPTURING_PHASE
        for node in reversed(path):
            if event._stopped:
                break
            node._invoke(event, "capture")
        if not event._stopped:
            event.eventPhase = Event.AT_TARGET
            self._invoke(event, "target")
        if event.bubbles:
            event.eventPhase = Event.BUBBLING_PHASE
            for node in path:
                if event._stopped:
                    break
                node._invoke(event, "bubble")
        event.eventPhase, event.currentTarget = Event.NONE, None
        return not event.defaultPrevented

    def click(self):
        """Like a mouse click: fires `click`, then does what a click does (ticks a checkbox, presses a
        button, opens an image, ...). Inside a running session the session handles it."""
        action = _SESSION.get("click")
        if action is not None:
            return action(self)
        if self.dispatchEvent(MouseEvent("click")):
            self._default_click()

    def _default_click(self):
        if isinstance(self, input_) and self.kind in ("checkbox", "radio"):
            was = self.checked
            if self.kind == "checkbox":
                self.checked = not was
            else:
                name, root = self.attributes.get("name"), self.ownerDocument
                for other in (root.walk() if root is not None and name else []):
                    if isinstance(other, input_) and other.kind == "radio" and other.attributes.get("name") == name:
                        other.checked = False
                self.checked = True
            if self.checked != was:
                self.dispatchEvent(Event("input", bubbles=True))
                self.dispatchEvent(Event("change", bubbles=True))
        elif isinstance(self, (button, input_)) and getattr(self, "kind", "") in ("submit", "reset"):
            owner = self.closest("form")
            if owner is not None and self.kind == "submit":
                owner.requestSubmit(self)
            elif owner is not None and owner.dispatchEvent(Event("reset", bubbles=True, cancelable=True)):
                owner.reset()
        elif isinstance(self, label):
            target = self._label_control()
            if target is not None:
                target.click()

    def focus(self):
        action = _SESSION.get("focus")
        if action is not None:
            return action(self)
        root = self.ownerDocument
        if root is not None:
            root._active = self

    def blur(self):
        root = self.ownerDocument
        if root is not None and root._active is self:
            root._active = None


for _event_name in ("click", "dblclick", "change", "input", "submit", "reset", "focus", "blur",
                    "keydown", "keyup", "mousedown", "mouseup", "mouseover", "mouseout", "select", "load"):
    setattr(_DOMMixin, "on" + _event_name, _event_property(_event_name))
del _event_name


document = None            # the page parsed last (parse_html_to_terminal sets it), like the browser's global


class _CallableList(list):
    """document.forms is a list, and document.forms() still works."""

    def __call__(self):
        return list(self)
RENDER_ERRORS = []            # (tag, message) for elements that couldn't be drawn; the browser shows them in its console


def _render_child(child):
    """str(child), but an element the renderer chokes on is drawn as plain text instead of aborting the page."""
    try:
        return str(child)
    except RecursionError:
        raise
    except Exception as exc:
        RENDER_ERRORS.append((getattr(child, "tag", "?"), f"{type(exc).__name__}: {exc}"))
        try:
            return child.text_content() if isinstance(child, Element) else ""
        except Exception:
            return ""


_RULES = {"key": None, "by_id": {}, "by_class": {}, "by_tag": {}, "any": []}


def _rule_index():
    """The stylesheet's selectors, parsed once and filed under the most selective part of their last compound
    (id, class, tag), so an element only has to be checked against rules that could possibly apply to it."""
    key = (id(STYLES), getattr(STYLES, "version", None), len(STYLES))
    if _RULES["key"] == key and key[1] is not None:
        return _RULES
    by_id, by_class, by_tag, anyrule = {}, {}, {}, []
    for order, (selector, rule_styles) in enumerate(STYLES.items()):
        for part in _split_list(selector):
            try:
                chain = _parse_selector(part)
                if not chain:
                    continue
                entry = (_specificity(chain), order, chain, rule_styles)
            except Exception:                            # a selector we can't handle: skip that rule
                continue
            comp = chain[-1][1]
            if comp["id"]:
                by_id.setdefault(comp["id"], []).append(entry)
            elif comp["classes"]:
                by_class.setdefault(comp["classes"][0], []).append(entry)
            elif comp["tag"]:
                by_tag.setdefault(comp["tag"], []).append(entry)
            else:
                anyrule.append(entry)
    _RULES.update(key=key, by_id=by_id, by_class=by_class, by_tag=by_tag, any=anyrule)
    return _RULES


def _matching_rules(el):
    """[(specificity, order, declarations)] for every stylesheet rule that matches `el`."""
    index = _rule_index()
    attrs = el.attributes
    candidates = []
    eid = attrs.get("id")
    if eid and isinstance(eid, str) and eid in index["by_id"]:
        candidates.extend(index["by_id"][eid])
    cls = attrs.get("class")
    if cls and index["by_class"]:
        for c in set(_split_classes(str(cls))):
            if c in index["by_class"]:
                candidates.extend(index["by_class"][c])
    tag = str(getattr(el, "tag", "") or "").lower()
    if tag in index["by_tag"]:
        candidates.extend(index["by_tag"][tag])
    candidates.extend(index["any"])
    found = []
    for spec, order, chain, rule_styles in candidates:
        try:
            if _chain_matches(el, chain):
                found.append((spec, order, rule_styles))
        except Exception:
            continue
    return found


class Element(_DOMMixin):
    default_styles = {}
    tag: str

    def __init__(self, parent=None, children=None, **attrs):
        self.parent = None
        if isinstance(attrs.get("style"), str):          # style="color: red" given as a string
            attrs["style"] = _parse_inline_style(attrs["style"])
        self.attributes = attrs
        self.children : list[Element|Text] = []
        self._compute_styles()

        if parent is not None:
            parent.add(self)

        if children is None:
            children = []
        elif not isinstance(children, list):
            children = [children]
        seen = set()
        for child in children:
            if isinstance(child, (Text, Element)) and child.parent is None:
                if id(child) in seen:                    # the same child listed twice
                    continue
                seen.add(id(child))
                self.children.append(child)
                child.set_parent(self)
            else:
                self.add(child)

    def add(self, child):
        if isinstance(child, str):
            child = Text(child)
        if not isinstance(child, (Text, Element)):
            raise TypeError(f"Invalid child type: {type(child)}")
        if child in self.children:
            return child
        old = child.parent
        if old is not None and old is not self and child in old.children:
            old.children.remove(child)
        self.children.append(child)
        child.set_parent(self)
        return child

    def set_parent(self, parent):
        self.parent = parent
        self._compute_styles()

    def _compute_styles(self):
        if _STYLE_DEFER[0]:                              # the page is still being built: one pass at the end does it all
            if "styles" not in self.__dict__:
                self.styles = {}
            return
        found = _matching_rules(self)
        found.sort(key=lambda item: item[:2])            # specificity first, then source order
        matched_styles = {}
        for _, _, rule_styles in found:
            matched_styles.update(rule_styles)

        merged = (
            inherited_styles(self.parent)
            | self.default_styles
            | ({"display": "none"} if self.has_attr("hidden") else {})
            | matched_styles
            | self.attributes.get("style", {})
        )
        self.styles = _fill_variables(merged)
        if self.styles is not merged:                    # a var() that couldn't be resolved: fall back to the inherited value
            for key, value in inherited_styles(self.parent).items():
                self.styles.setdefault(key, value)
        for child in self.children:
            child._compute_styles()

    def text_content(self):
        return "".join(
            c.text if isinstance(c, Text) else c.text_content() for c in self.children
        )

    def _rendered_children(self):
        return [c for c in self.children if not _display_none(c)]      # display: none

    def _inner(self):
        out = ""
        for child in self._rendered_children():
            piece = _render_child(child)
            block = _is_blockish(child)
            if block and out and not visible(out).endswith("\n"):
                out += "\n"
            out += piece
            if block and not isinstance(child, BlockElement) and piece and not visible(piece).endswith("\n"):
                out += "\n"                      # display: block on an inline element ends its line too
        return out

    def __str__(self):
        text = self._inner()
        if _MARKING["form"] is not None:
            tab_index = _tab_index(self)
            if tab_index is not None and tab_index >= 0 and not _is_hidden(self):
                return f"\x1b]777;s{id(self)}\x07{text}\x1b]777;e{id(self)}\x07"
        return text
    def __repr__(self):
        return self._repr(depth=0)

    def _repr(self, depth=0):
        pad = "  " * depth
        attrs = self._format_attrs()          # reuses the existing helper
        tag = self.tag
        # use the first CSS class name as a hint if there's no tag? no — keep it simple

        if not self.children:
            return f"{pad}<{tag}{attrs}></{tag}>"

        # single Text child -> inline
        if len(self.children) == 1 and isinstance(self.children[0], Text):
            inner = self.children[0].text
            return f"{pad}<{tag}{attrs}>{inner}</{tag}>"

        lines = [f"{pad}<{tag}{attrs}>"]
        for child in self.children:
            if isinstance(child, Text):
                # whitespace-only runs collapse to nothing, like HTML rendering
                text = child.text.strip()
                if text:
                    lines.append(f"{pad}  {text}")
            else:
                lines.append(child._repr(depth + 1))
        lines.append(f"{pad}</{tag}>")
        return "\n".join(lines)
    def render(self):
        print(str(self))

    def has_attr(self, name):
        """HTML-style boolean attribute: present means on (``required``, ``checked``...)."""
        return name in self.attributes and self.attributes[name] is not False

    def walk(self):
        """Yield every descendant element, depth first."""
        for child in self.children:
            if isinstance(child, Element):
                yield child
                yield from child.walk()

    def _format_attrs(self):
        parts = []
        for key, value in self.attributes.items():
            if value is False:
                continue
            if value is None or value is True:          # bare boolean attribute
                parts.append(key)
                continue
            if key == "style" and isinstance(value, dict):
                value = "; ".join(f"{k}: {v}" for k, v in value.items())
            parts.append(f'{key}="{value}"')
        return (" " + " ".join(parts)) if parts else ""

    def _container(self):
        node = self.parent
        while node is not None and not isinstance(node, div):
            node = node.parent
        return node

    def container_size(self):
        box = self._container()
        return (box._inner_w, box._inner_h) if box else (WIDTH, VIEWPORT_H)

    def getElementById(self, id):
        if self.attributes.get("id") == id:
            return self
        for child in self.children:
            if isinstance(child, Element):
                found = child.getElementById(id)
                if found is not None:
                    return found
        return None
    @property
    def innerText(self):
        """Rendered text of the descendants (styles, text-transform, whitespace collapsing applied)."""
        return "".join(str(c) for c in self._rendered_children())

    @property
    def innerHTML(self):
        """Serialized HTML of the children."""
        return "".join(self._serialize_child(c) for c in self.children)

    def _serialize_child(self, child):
        if isinstance(child, Text):
            if child.parent is not None and child.parent.tag in ("style", "script"):
                return child.text                          # raw text elements aren't escaped
            return _html.escape(child.text, quote=False)
        # Element
        tag = child.tag
        attrs = child._format_attrs()
        if isinstance(child, SelfClosingElement) or tag in VOID_TAGS:
            return f"<{tag}{attrs} />"
        inner = "".join(self._serialize_child(c) for c in child.children)
        return f"<{tag}{attrs}>{inner}</{tag}>"
    
    @innerHTML.setter
    def innerHTML(self, value):
        """Replace the children with the nodes parsed from `value` (an HTML fragment)."""
        self._replace_children(_parse_html_fragment(str(value)))

    @innerText.setter
    def innerText(self, value):
        """Replace the children with a single text node."""
        self._replace_children([Text(str(value))])

    def _replace_children(self, nodes):
        for child in self.children:
            child.parent = None
        self.children = []
        for node in nodes:
            self.add(node)
        self._changed()
    def querySelectorAll(self, selector):
        """Every descendant (depth-first, document order) matching `selector`. Returns a list.

        Supports the same selectors as the CSS engine: tag, *, #id, .class, [attr],
        [attr=v] and friends, :first-child :last-child :only-child :empty :required
        :optional :disabled :enabled :checked :not(...), plus descendant and > combinators
        and comma-separated lists. Sibling combinators (+ ~) and :hover etc. never match.
        """
        chains = [c for part in _split_list(selector)
                if (c := _parse_selector(part)) is not None]
        if not chains:
            return []
        return [el for el in self.walk() if any(_chain_matches(el, c) for c in chains)]

    def querySelector(self, selector):
        """The first descendant matching `selector` (document order), or None."""
        chains = [c for part in _split_list(selector)
                if (c := _parse_selector(part)) is not None]
        if not chains:
            return None
        for el in self.walk():
            if any(_chain_matches(el, c) for c in chains):
                return el
        return None
class Text(_TextMixin):
    def __init__(self, text, parent=None, **attrs):
        self.text = text
        self.attributes = attrs
        self.parent = None
        self.styles = dict(attrs.get("style", {}))
        if parent is not None:
            parent.add(self)

    def set_parent(self, parent):
        self.parent = parent
        self._compute_styles()

    def _compute_styles(self):
        if _STYLE_DEFER[0]:
            return
        self.styles = inherited_styles(self.parent) | self.attributes.get("style", {})

    def _collapse(self, text):
        text = re.sub(r"\s+", " ", text)
        parent = self.parent
        if parent is None:
            return text

        sibs = parent._rendered_children()
        idx = sibs.index(self)
        prev = sibs[idx - 1] if idx > 0 else None
        nxt = sibs[idx + 1] if idx + 1 < len(sibs) else None

        if isinstance(parent, (BlockElement, td, th)):
            if prev is None:
                text = text.lstrip()
            if nxt is None:
                text = text.rstrip()

        if isinstance(prev, br):
            text = text.lstrip()
        if isinstance(prev, Text) and prev.text[-1:].isspace():
            text = text.lstrip()

        if text.isspace() and (isinstance(prev, BlockElement) or isinstance(nxt, BlockElement)):
            return ""
        return text

    def __str__(self):
        text = self.text
        if self.styles.get("white-space") != "pre":
            text = self._collapse(text)
        if self.styles.get("text-transform") in TEXT_TRANSFORMS:
            text = TEXT_TRANSFORMS[self.styles["text-transform"]](text)
        if self.styles.get("vertical-align") == "super":
            text = text.translate(SUPERSCRIPT)
        elif self.styles.get("vertical-align") == "sub":
            text = text.translate(SUBSCRIPT)
        return apply_styles(text, self.styles)

    def __repr__(self):
        return self.text

    def render(self):
        print(str(self))

    @staticmethod
    def parse_color(color: str) -> str:
        """'r;g;b' for a CSS colour. Understands names, #rgb / #rgba / #rrggbb / #rrggbbaa, rgb() / rgba() / hsl() / hsla()
        (commas or spaces, % values, a / alpha), and picks the colour out of shorthands such as
        'url(x) no-repeat #111'. Raises ValueError for anything else (transparent, var(), gradients ...)."""
        text = str(color).strip().lower()
        text = re.sub(r"\s*!important\s*$", "", text)
        found = _color_value(text)
        if found is None:
            for token in _css_tokens(text):
                found = _color_value(token)
                if found is not None:
                    break
        if found is None:
            raise ValueError(f"Invalid color format: {color}")
        return found


def _css_tokens(text):
    """Split a CSS value on spaces that are not inside parentheses or quotes."""
    out, cur, depth, quote = [], "", 0, ""
    for ch in text:
        if quote:
            cur += ch
            quote = "" if ch == quote else quote
        elif ch in "\"'":
            cur, quote = cur + ch, ch
        elif ch == "(":
            depth, cur = depth + 1, cur + ch
        elif ch == ")":
            depth, cur = max(depth - 1, 0), cur + ch
        elif ch.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def _cssnum(token, scale=1.0):
    token = token.strip()
    if token.endswith("%"):
        return float(token[:-1]) / 100 * scale
    return float(token)


def _color_value(text):
    """'r;g;b' for one colour token, or None (also None for fully transparent colours)."""
    text = KNOWN_COLORS.get(text, text)
    try:
        if text.startswith("#"):
            hexa = text[1:]
            if len(hexa) in (3, 4):
                hexa = "".join(ch * 2 for ch in hexa)
            if len(hexa) not in (6, 8):
                return None
            if len(hexa) == 8 and int(hexa[6:], 16) == 0:
                return None
            r, g, b = (int(hexa[i:i + 2], 16) for i in (0, 2, 4))
            return f"{r};{g};{b}"
        m = re.fullmatch(r"(rgba?|hsla?)\((.*)\)", text, re.S)
        if not m:
            return None
        parts = [p for p in re.split(r"[,\s/]+", m.group(2).strip()) if p]
        if len(parts) < 3:
            return None
        if len(parts) > 3 and _cssnum(parts[3]) <= 0:                      # alpha 0: invisible
            return None
        if m.group(1).startswith("rgb"):
            r, g, b = (max(0, min(255, round(_cssnum(x, 255)))) for x in parts[:3])
            return f"{r};{g};{b}"
        import colorsys
        hue = parts[0]
        for unit, per_turn in (("deg", 360.0), ("grad", 400.0), ("rad", 6.283185307), ("turn", 1.0)):
            if hue.endswith(unit):
                hue, per = hue[:-len(unit)], per_turn
                break
        else:
            per = 360.0
        h = (float(hue) / per) % 1.0
        sat, lig = max(0.0, min(1.0, _cssnum(parts[1]))), max(0.0, min(1.0, _cssnum(parts[2])))
        r, g, b = (round(c * 255) for c in colorsys.hls_to_rgb(h, lig, sat))
        return f"{r};{g};{b}"
    except (ValueError, IndexError, ZeroDivisionError):
        return None


def _safe_color(value):
    """parse_color() that returns None instead of raising."""
    try:
        return Text.parse_color(value)
    except (ValueError, TypeError):
        return None


# ---- CSS custom properties: --name: value  and  var(--name, fallback) -------------------------------------------
_VAR_RE = re.compile(r"var\(\s*(--[^\s,)]+)\s*(?:,\s*((?:[^()]|\([^()]*\))*?))?\s*\)", re.I)


def _resolve_vars(value, custom):
    """`value` with every var(--x, fallback) filled in, or None if one can't be (the declaration is then ignored)."""
    if not isinstance(value, str) or "var(" not in value.lower():
        return value
    for _ in range(10):
        found = False

        def fill(m):
            nonlocal found
            found = True
            got = custom.get(m.group(1))
            return got if got is not None else (m.group(2) if m.group(2) is not None else "\0")

        value = _VAR_RE.sub(fill, value)
        if "\0" in value:
            return None
        if not found:
            break
    return None if "var(" in value.lower() else value.strip()


_COLOR_PROPS = ("color", "background")


def _valid_declaration(prop, value):
    """False for a declaration the renderer can tell is unusable, so it is skipped instead of overriding a good one."""
    if not isinstance(value, str):
        return True
    low = value.strip().lower()
    if not low or "var(" in low:
        return bool(low)                                   # can only be checked once variables are filled in
    if prop == "color":
        return _safe_color(low) is not None
    if prop == "background":
        return "gradient(" in low or _safe_color(low) is not None
    return True


class BlockElement(Element):
    margin = 0

    def _indent_width(self):
        return 0

    def avail_width(self):
        base, _ = self.container_size()
        used, node = 0, self
        while node is not None and not isinstance(node, div):
            if isinstance(node, BlockElement):
                used += node._indent_width()
            node = node.parent
        return max(base - used, 1)

    def _inner(self):
        out = super()._inner()
        if self.styles.get("white-space") == "pre":
            return out
        width = self.avail_width()
        return "\n".join(w for line in out.split("\n") for w in wrap_line(line, width))

    def _content(self):
        return self._inner()

    def __str__(self):
        out = self._content()
        if _MARKING["form"] is not None:
            tab_index = _tab_index(self)
            if tab_index is not None and tab_index >= 0 and not _is_hidden(self) and visible(out):
                out = f"\x1b]777;s{id(self)}\x07{out}\x1b]777;e{id(self)}\x07"
        if not visible(out).endswith("\n"):
            out += "\n"
        return out + "\n" * self.margin


class SelfClosingElement(Element):
    def __init__(self, parent=None, children=None, **attrs):
        super().__init__(parent, children=children, **attrs)

    def __repr__(self):
        return f"<{self.tag}{self._format_attrs()} />"
    
    def _repr(self, depth=0):
        return "  " * depth + self.__repr__()

def _parse_html_fragment(fragment):
    """Parse an HTML string into a flat list of Text/Element nodes (no wrapping document)."""
    parser = _HTMLTreeParser()
    parser.feed(fragment)
    parser.close()
    return _flatten_nodes(parser.root.children)


def _node_to_python(node):
    """One parsed node as Text/Element objects."""
    return _flatten_nodes([node])


import json

class _StorageMeta(type):
    """Makes localStorage.setItem(...) work on the class itself, like the browser's global: those calls go
    to the default store (see get_local_storage()). localStorage["file.json"] still gives a scoped store."""
    _API = ("getItem", "setItem", "removeItem", "clear", "key", "length", "get", "keys", "values", "items")

    def __getattribute__(cls, name):
        if name in type.__getattribute__(cls, "_API"):
            return getattr(get_local_storage(), name)
        return super().__getattribute__(name)


class localStorage(metaclass=_StorageMeta):
    """Web-Storage-style key/value store, persisted as JSON.

    Two ways to get a store:

        store = localStorage["path/to/file.json"]   # scoped, via __class_getitem__
        store = localStorage("path/to/file.json")   # equivalent

    Then use it like the browser API, with a few Python conveniences:

        store["k"] = v            # setItem (v coerced to str)
        del store["k"]            # removeItem (raises KeyError if missing)
        store["k"]                # __getitem__ (raises KeyError if missing)
        store.get("k")            # None if missing
        "k" in store              # membership
        len(store)                # count
        store.key(i)              # i-th key, or None
        store.getItem("k")        # str or None
        store.setItem("k", v)
        store.removeItem("k")     # idempotent
        store.clear()

    `_default_path` is what a page's script sets in main(); `localStorage[path]`
    and `localStorage(path)` both fall back to it when called with no argument.
    """

    _default_path = None
    _instances = {}          # path -> store, so scoped access is a singleton per file

    # -- construction ----------------------------------------------------
    def __init__(self, path=None):
        self.path = path or type(self)._default_path
        if not self.path:
            raise ValueError("localStorage needs a path")
        self._data = {}
        self._load()

    @classmethod
    def __class_getitem__(cls, path):
        """`localStorage["file.json"]` -> the (cached) store for that path."""
        if path not in cls._instances:
            cls._instances[path] = cls(path)
        return cls._instances[path]

    # -- persistence -----------------------------------------------------
    def _load(self):
        try:
            with open(self.path, "r", encoding="utf-8") as fh:
                self._data = json.load(fh)
        except (OSError, ValueError):
            self._data = {}

    def _save(self):
        try:
            folder = os.path.dirname(os.path.abspath(self.path))
            os.makedirs(folder, exist_ok=True)
            temp = self.path + ".tmp"
            with open(temp, "w", encoding="utf-8") as fh:
                json.dump(self._data, fh, indent=2, sort_keys=True)
            os.replace(temp, self.path)            # atomic: a crash never leaves half a file
        except OSError:
            pass                                   # read-only fs: stay in-memory

    # -- dict-like -------------------------------------------------------
    def __getitem__(self, key):
        return self._data[str(key)]

    def __setitem__(self, key, value):
        self._data[str(key)] = str(value)
        self._save()

    def __delitem__(self, key):
        del self._data[str(key)]
        self._save()

    def __contains__(self, key):
        return str(key) in self._data

    def __len__(self):
        return len(self._data)

    def __iter__(self):
        return iter(self._data)

    def keys(self):    return self._data.keys()
    def values(self):  return self._data.values()
    def items(self):   return self._data.items()

    # -- Web Storage API -------------------------------------------------
    def getItem(self, key):
        return self._data.get(str(key))

    def setItem(self, key, value):
        self._data[str(key)] = str(value)
        self._save()

    def removeItem(self, key):
        if str(key) in self._data:
            del self._data[str(key)]
            self._save()

    def clear(self):
        self._data.clear()
        self._save()

    def key(self, index):
        try:
            return list(self._data)[index]
        except (IndexError, TypeError):
            return None

    @property
    def length(self):
        return len(self._data)

    def get(self, key, default=None):
        return self._data.get(str(key), default)

    def __repr__(self):
        return f"localStorage({self.path!r}, {len(self._data)} keys)"
# ------------------------------------------------------ document structure
class HTML(Element):
    tag = "html"

    def __init__(self, children=None, **attrs):
        super().__init__(None, children, **attrs)

    def render(self):
        print(str(self).rstrip("\n"))

    def __str__(self):
        return super().__str__().replace("\u00a0", " ")     # see _atomic(): fields use non-breaking spaces

    _active = None
    _js = None

    @property
    def js(self):
        """The page's JavaScript engine (None if it has no scripts)."""
        return self._js

    def runScript(self, code):
        """Run JavaScript against this page (creating the engine on first use)."""
        engine = js_enable(self, force=True)
        return engine.run(code)

    @property
    def forms(self):
        """document.forms[0]; document.forms() works too."""
        return _CallableList(el for el in self.walk() if isinstance(el, form))

    @property
    def images(self):
        return [el for el in self.walk() if isinstance(el, img)]

    @property
    def links(self):
        return [el for el in self.walk() if isinstance(el, a) and el.has_attr("href")]

    @property
    def documentElement(self):
        return self

    @property
    def head(self):
        return self.querySelector("head")

    @property
    def body(self):
        return self.querySelector("body")

    @property
    def activeElement(self):
        return self._active or self.body

    @property
    def title(self):
        node = self.querySelector("title")
        return _squash(node.text_content()) if node is not None else ""

    @title.setter
    def title(self, value):
        node = self.querySelector("title")
        if node is None:
            node = title()
            (self.head if self.head is not None else self).append(node)
        node.textContent = value

    def createElement(self, tag, **attrs):
        tag = str(tag).lower()
        cls = HTML_TAGS.get(tag)
        if cls is None:
            element = Generic(**attrs)
            element.tag = tag
            return element
        return cls(**attrs)

    def createTextNode(self, text):
        return Text(str(text))

    def interact(self, redraw=True, mode="inline"):
        """Let the user use the page (edit its forms, open its images) and return what was submitted.
        Listeners added with addEventListener run as it happens; `DOMContentLoaded` fires first.
        Anything they console.log() is printed when the session ends."""
        if not getattr(self, "_ready", False):
            self.dispatchEvent(Event("DOMContentLoaded", bubbles=True))
            self._ready = True
        try:
            return self._interact(redraw, mode)
        finally:
            console.flush()

    def _interact(self, redraw=True, mode="inline"):
        """Fill in every <form> with prompt_toolkit.

        Returns one dict per form (``None`` where the user cancelled); nothing is
        printed about the submitted values. With
        ``redraw`` the screen is cleared and the page re-rendered so the fields
        show what was typed. ``mode`` is "inline" (edit on the page itself), "tabs"
        (fields in a panel under the page) or "prompts" (one question at a time).
        """
        results = []
        if not (_INTERACTIVE and _is_tty()):
            return results
        if not self.forms():                      # no forms, but maybe pictures to look at
            if mode == "inline" and any(isinstance(el, (img, input_, select, textarea, button)) and not _is_hidden(el)
                                        for el in self.walk()):
                self._browse()
            return results
        for f in self.forms():
            data = f.fill(mode=mode)
            results.append(data)
            if data is None:
                print(apply_styles("form cancelled", {"color": "gray"}))
                continue
            if redraw:
                pt_clear()
                self.render()
        return results

    def _browse(self):
        """A page with images but no form: Tab or click to an image, Enter opens it, Ctrl+C leaves."""
        viewer = form()
        viewer.parent = self                      # lets it draw this page without being part of it
        viewer.children = [self]                  # ...and makes every control on the page its own
        viewer._page_mode = True
        try:
            while viewer._run_inline([]) is _REFRESH:      # a listener changed the page: draw it again
                pass
        except (KeyboardInterrupt, EOFError):
            pass
        pt_clear()
        self.render()


class head(Element):
    tag = "head"


class title(Element):
    tag = "title"

    def __str__(self):
        if not ANSI_OK:
            return ""
        return f"\033]0;{self.text_content()}\a"


class style(Element):
    tag = "style"

    def __init__(self, parent=None, children=None, **attrs):
        super().__init__(parent, children, **attrs)
        self._parse_css()

    def _parse_css(self):
        if _media_ok(self.attributes.get("media")):
            _add_stylesheet(self.text_content())

    def __str__(self):
        return ""


class script(Element):
    tag = "script"

    def __str__(self):
        return ""



# ------------------------------------------------------- <link>, <meta> and stylesheets
PAGE_URL = ""            # address of the page being shown; relative src / href values resolve against it
USER_AGENT = "Mozilla/5.0 (X11; Linux x86_64) TUI-Browser/1.0"


def candidate_urls(src, root=None):
    """Absolute addresses to try, in order, for `src` found in a page at `root`.
    First the normal resolution. Then, because pages are often opened from a folder instead of a server:
      * local page, "/s.js": the page's own folder and each parent folder (where the site's "/" would be);
      * web page, "/s.js": relative to the page's folder (for sites that are served from a sub-path)."""
    src = str(src or "").strip()
    root = root or PAGE_URL
    if not src or src.startswith(("data:", "blob:", "javascript:")) or not root:
        return [src] if src else []
    first = urllib.parse.urljoin(root, src)
    parts = urllib.parse.urlsplit(root)
    rooted = src.startswith("/") and not src.startswith("//")
    rel = src.lstrip("/").split("#")[0]
    if parts.scheme == "file" and rooted:
        path = urllib.request.url2pathname(urllib.parse.unquote(parts.path))
        folder, found, steps = os.path.dirname(path), [], 0
        while folder and steps < 12:                       # the page's folder first, then each parent
            found.append(urllib.parse.urljoin(Path(folder).as_uri() + "/", rel))
            parent = os.path.dirname(folder)
            if parent == folder:
                break
            folder, steps = parent, steps + 1
        found.append(first)                                # the real filesystem root, last
    elif parts.scheme in ("http", "https") and rooted:
        found = [first, urllib.parse.urljoin(root, rel)]   # the site root, then relative to the page's folder
    else:
        found = [first]
    found = list(dict.fromkeys(found))
    return found


FETCH_HOOK = None        # set by the browser: fetch(url, referer, limit) -> bytes, sharing its cookies and cache


def fetch_url_bytes(full, limit=30_000_000):
    """Bytes behind an absolute http(s):// or file:// URL."""
    parts = urllib.parse.urlsplit(full)
    if parts.scheme in ("http", "https") and FETCH_HOOK is not None:
        try:
            return FETCH_HOOK(full, PAGE_URL, limit)
        except Exception as exc:
            raise ImageError(f"couldn't download {full} ({exc})")
    if parts.scheme in ("http", "https"):
        request = urllib.request.Request(full, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(request, timeout=10) as response:
                return response.read(limit)
        except Exception as exc:
            raise ImageError(f"couldn't download {full} ({exc})")
    if parts.scheme == "file":
        path = urllib.request.url2pathname(parts.path)
        try:
            with open(path, "rb") as handle:
                return handle.read()
        except OSError as exc:
            raise ImageError(f"couldn't open {path} ({exc.strerror or exc})")
    raise ImageError(f"can't load {full}")


def _resource_bytes(src, base=None):
    """Bytes from a data: URI, an http(s) URL or a file. Relative addresses resolve against `base`
    (a URL) or the page's PAGE_URL; without a PAGE_URL they are files relative to `base` / IMAGE_BASE_DIR."""
    src = str(src or "").strip()
    if not src:
        raise ImageError("no address was given")
    if PAGE_URL and not src.startswith("data:"):
        root = base if (base and "://" in base[:12]) else PAGE_URL
        tried, last = [], None
        for full in candidate_urls(src, root):
            try:
                return fetch_url_bytes(full)
            except ImageError as exc:
                tried.append(full)
                last = exc
        extra = f" (also tried {', '.join(tried[1:3])})" if len(tried) > 1 else ""
        raise ImageError(f"{last}{extra}" if last else f"can't load {src}")
    if src.startswith("data:"):
        header, _, payload = src.partition(",")
        try:
            if ";base64" in header:
                return base64.b64decode(payload)
            return urllib.parse.unquote_to_bytes(payload)
        except Exception:
            raise ImageError("the data: URI is not valid")
    if src.startswith(("http://", "https://")):
        try:
            with urllib.request.urlopen(src, timeout=10) as response:
                return response.read(30_000_000)
        except Exception as exc:
            raise ImageError(f"couldn't download {src} ({exc})")
    path = src if os.path.isabs(src) else os.path.join(base or IMAGE_BASE_DIR, src)
    try:
        with open(path, "rb") as handle:
            return handle.read()
    except OSError as exc:
        raise ImageError(f"couldn't open {src} ({exc.strerror or exc})")


def _resource_text(src, base=None):
    return _resource_bytes(src, base).decode("utf-8", errors="replace")


def _media_length(text):
    """A CSS length in px (em / rem = 16px), or None."""
    m = re.fullmatch(r"\s*(-?[\d.]+)\s*(px|em|rem|ch|vw|vh|pt|cm|mm|in)?\s*", text or "")
    if not m:
        return None
    unit = {"px": 1, None: 1, "em": 16, "rem": 16, "ch": 8, "pt": 96 / 72, "cm": 96 / 2.54, "mm": 96 / 25.4, "in": 96,
            "vw": WIDTH * 8 / 100, "vh": VIEWPORT_H * 16 / 100}[m.group(2)]
    return float(m.group(1)) * unit


def _color_scheme():
    return "light" if os.environ.get("TUIBROWSER_COLOR_SCHEME", "dark").lower() == "light" else "dark"


def _media_feature(name, value):
    """Does one media feature, e.g. (min-width: 600px), hold for a terminal window? A cell counts as 8 x 16 px."""
    width, height = WIDTH * 8, VIEWPORT_H * 16
    name, value = name.strip().lower(), (value or "").strip().lower()
    if name in ("width", "min-width", "max-width", "height", "min-height", "max-height", "device-width", "min-device-width",
                "max-device-width", "device-height", "min-device-height", "max-device-height"):
        have = height if "height" in name else width
        if not value:
            return have > 0
        want = _media_length(value)
        if want is None:
            return False
        return have >= want if name.startswith("min-") else have <= want if name.startswith("max-") else abs(have - want) < 1
    if name in ("aspect-ratio", "min-aspect-ratio", "max-aspect-ratio"):
        m = re.fullmatch(r"([\d.]+)\s*(?:/\s*([\d.]+))?", value)
        if not m or not float(m.group(2) or 1):
            return not value
        want, have = float(m.group(1)) / float(m.group(2) or 1), width / height
        return have >= want if name.startswith("min-") else have <= want if name.startswith("max-") else abs(have - want) < 0.01
    if name == "orientation":
        return not value or value == ("landscape" if width >= height else "portrait")
    if name == "prefers-color-scheme":
        return not value or value == _color_scheme()
    if name in ("resolution", "min-resolution", "max-resolution", "-webkit-min-device-pixel-ratio", "min--moz-device-pixel-ratio",
                "-webkit-max-device-pixel-ratio", "-webkit-device-pixel-ratio"):
        m = re.fullmatch(r"([\d.]+)\s*(dppx|x|dpi|dpcm)?", value)
        if not m:
            return False
        want = float(m.group(1)) / {"dpi": 96, "dpcm": 96 / 2.54}.get(m.group(2), 1)
        if name.startswith(("min", "-webkit-min")):          # a terminal is 1 device pixel per CSS pixel
            return 1 >= want
        if name.startswith(("max", "-webkit-max")):
            return 1 <= want
        return abs(1 - want) < 0.01
    exact = {"prefers-reduced-motion": "no-preference", "prefers-contrast": "no-preference", "prefers-reduced-data": "no-preference",
             "prefers-reduced-transparency": "no-preference", "forced-colors": "none", "inverted-colors": "none",
             "hover": "hover", "any-hover": "hover", "pointer": "fine", "any-pointer": "fine", "display-mode": "browser",
             "scan": "progressive", "update": "fast", "overflow-block": "scroll", "overflow-inline": "scroll", "scripting": "enabled",
             "color-gamut": "srgb", "dynamic-range": "standard"}
    if name in exact:
        return not value or value == exact[name] or (name == "color-gamut" and value == "srgb")
    if name == "color":
        return not value or int(re.sub(r"\D", "", value) or 0) <= 8
    if name == "min-color":
        return int(re.sub(r"\D", "", value) or 0) <= 8
    if name in ("monochrome", "grid"):
        return value in ("0",)
    if name in ("max-monochrome",):
        return True
    return False


_RANGE_RE = re.compile(r"^(?:(\S+?)\s*(<=|>=|<|>|=)\s*)?([a-z-]+)\s*(?:(<=|>=|<|>|=)\s*(\S+))?$")


def _media_condition(text):
    text = text.strip()
    if not text:
        return True
    for word, combine in (("or", any), ("and", all)):
        parts = _split_words(text, word)
        if len(parts) > 1:
            return combine(_media_condition(p) for p in parts)
    if text.startswith("not ") or text.startswith("not("):
        return not _media_condition(text[3:])
    if text.startswith("(") and _matching(text, 0, "(", ")") == len(text) - 1:
        inner = text[1:-1].strip()
        if inner.startswith("(") or re.match(r"^(not|only)\b", inner) or _split_words(inner, "and") != [inner] or _split_words(inner, "or") != [inner]:
            return _media_condition(inner)
        if ":" in inner and not re.search(r"[<>]", inner):
            name, _, value = inner.partition(":")
            return _media_feature(name, value)
        m = _RANGE_RE.match(inner)
        if m and (m.group(2) or m.group(4)):                       # (width >= 600px), (400px <= width <= 700px)
            left, lop, feat, rop, right = m.groups()
            flip = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "=": "="}
            checks = []
            if lop:
                checks.append((feat, flip[lop], left))
            if rop:
                checks.append((feat, rop, right))
            return all(_media_range(f, op, v) for f, op, v in checks)
        return _media_feature(inner, "")
    return False


def _media_range(feature, op, value):
    have = {"width": WIDTH * 8, "height": VIEWPORT_H * 16, "aspect-ratio": WIDTH * 8 / (VIEWPORT_H * 16)}.get(feature)
    if have is None:
        return False
    if feature == "aspect-ratio":
        m = re.fullmatch(r"([\d.]+)\s*(?:/\s*([\d.]+))?", value)
        want = float(m.group(1)) / float(m.group(2) or 1) if m and float(m.group(2) or 1) else None
    else:
        want = _media_length(value)
    if want is None:
        return False
    return {"<": have < want, "<=": have <= want, ">": have > want, ">=": have >= want, "=": abs(have - want) < 1}[op]


def _split_words(text, word):
    """Split on the word `and` / `or` when it stands alone outside parentheses."""
    out, depth, cur, i = [], 0, [], 0
    low = text
    while i < len(low):
        ch = low[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if depth == 0 and ch.isspace():
            m = re.match(r"\s+" + word + r"(?=\s|\()", low[i:])
            if m:
                out.append("".join(cur))
                cur = []
                i += m.end()
                continue
        cur.append(ch)
        i += 1
    out.append("".join(cur))
    return out


def _media_ok(query):
    """Does a media="..." / @media query apply to this terminal window? Screen and all do, print and speech don't, and
    width / height / colour-scheme conditions are checked against the window (a cell counts as 8 x 16 px)."""
    query = str(query or "").strip().lower()
    if not query:
        return True
    for one in _split_list(query):
        one = one.strip()
        negate = False
        m = re.match(r"^(not|only)\s+", one)
        if m:
            negate = m.group(1) == "not"
            one = one[m.end():]
        mtype = "all"
        m = re.match(r"^([a-z-]+)(?![\w(:-])", one)
        if m and m.group(1) not in ("not", "only") and not one.startswith("("):
            mtype, one = m.group(1), one[m.end():].strip()
            one = re.sub(r"^and\s+", "", one)
        ok = mtype in ("all", "screen", "tv", "projection", "handheld") and (not one or _media_condition(one))
        if ok != negate:
            return True
    return False


def _supports_ok(text):
    """@supports (...): everything this renderer could plausibly draw counts as supported; unknown selector() syntax does not."""
    text = text.strip()
    if not text:
        return False
    for word, combine in (("or", any), ("and", all)):
        parts = _split_words(text, word)
        if len(parts) > 1:
            return combine(_supports_ok(p) for p in parts)
    if text.startswith("not ") or text.startswith("not("):
        return not _supports_ok(text[3:])
    low = text.lower()
    if low.startswith("selector(") and text.endswith(")"):
        return _parse_selector(text[9:-1]) is not None
    if text.startswith("(") and _matching(text, 0, "(", ")") == len(text) - 1:
        inner = text[1:-1].strip()
        if inner.startswith(("(", "not ", "selector(")) or _split_words(inner, "and") != [inner] or _split_words(inner, "or") != [inner]:
            return _supports_ok(inner)
        if ":" in inner:
            prop, _, value = inner.partition(":")
            prop = prop.strip()
            return bool(prop) and _valid_declaration(prop if prop.startswith("--") else prop.lower(), value.strip())
    return False


def _statements(text):
    """Split CSS into [(prelude, block or None)] at the top level: `a, b { x: y }` -> ('a, b', ' x: y '); `@import 'x';` -> ("@import 'x'", None)."""
    out, pos, n = [], 0, len(text)
    while pos < n:
        i, quote = pos, ""
        while i < n:
            ch = text[i]
            if quote:
                if ch == "\\":
                    i += 1
                elif ch == quote:
                    quote = ""
            elif ch in "\"'":
                quote = ch
            elif ch == "(":
                end = _matching(text, i, "(", ")")
                i = end if end > 0 else n
            elif ch in ";{}":
                break
            i += 1
        if i >= n:
            tail = text[pos:].strip()
            if tail:
                out.append((tail, None))
            break
        ch = text[i]
        if ch == "{":
            end = _matching_brace(text, i)
            out.append((text[pos:i].strip(), text[i + 1:end]))
            pos = end + 1
        else:                                            # ';' ends a statement (a declaration, @import ...); a stray '}' is skipped
            if ch == ";" and text[pos:i].strip():
                out.append((text[pos:i].strip(), None))
            pos = i + 1
    return out


def _matching_brace(text, start):
    depth, quote, i, n = 0, "", start, len(text)
    while i < n:
        ch = text[i]
        if quote:
            if ch == "\\":
                i += 1
            elif ch == quote:
                quote = ""
        elif ch in "\"'":
            quote = ch
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return n


def _nest_selector(parent, child):
    """CSS nesting: '& p', '.x &', '> a', 'p' written inside a rule for `parent`."""
    ref = parent if len(_split_list(parent)) == 1 else f":is({parent})"
    parts = []
    for part in _split_list(child):
        part = part.strip()
        parts.append(part.replace("&", ref) if "&" in part else f"{ref} {part}")
    return ", ".join(parts)


def _block_rules(selector, block, base, depth):
    """(selector, declarations) pairs for one rule's block, including rules nested inside it."""
    if "{" not in block:
        decl = _parse_inline_style(block)
        if decl:
            yield selector, decl
        return
    own, nested = [], []
    for prelude, inner in _statements(block):
        if inner is None:
            own.append(prelude)
        else:
            nested.append((prelude, inner))
    decl = _parse_inline_style(";".join(own))
    if decl:
        yield selector, decl
    for prelude, inner in nested:
        low = prelude.lower()
        if low.startswith("@"):
            name = low.split(None, 1)[0].split("(")[0]
            cond = prelude[len(name):].strip()
            if (name == "@media" and _media_ok(cond)) or (name == "@supports" and _supports_ok(cond)) or \
                    (name == "@container" and _container_ok(cond)) or name in ("@layer", "@scope"):
                yield from _block_rules(selector, inner, base, depth)
        else:
            yield from _block_rules(_nest_selector(selector, prelude), inner, base, depth)


def _container_ok(cond):
    """@container [name] (min-width: 400px): there is no real container to measure, so the window stands in for it."""
    cond = re.sub(r"^[a-zA-Z_][\w-]*\s+(?=\()", "", cond.strip())
    cond = re.sub(r"\b(inline-size|block-size)\b", lambda m: "width" if m.group(1) == "inline-size" else "height", cond)
    return _media_condition(cond.lower()) if cond.startswith("(") or cond.startswith("not") else True


def _css_rules(text, base=None, depth=0):
    """Yield (selector, {property: value}) for every rule in some CSS.

    Follows @import (files are found relative to the importing stylesheet); applies @media / @supports / @container /
    @layer blocks that suit this window; understands nested rules (`.a { & .b { ... } }`); and skips other at-rules
    such as @font-face and @keyframes."""
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    for prelude, block in _statements(text):
        if prelude.startswith("@"):
            low = prelude.lower()
            name = re.match(r"@[\w-]+", low)
            name = name.group() if name else low
            if block is None:
                if name == "@import" and depth < 8:                                  # @import "x.css" screen;
                    m = re.match(r"""@import\s+(?:url\(\s*)?["']?([^"')\s]+)["']?\s*\)?\s*(.*)$""", prelude, re.S | re.I)
                    if m and _media_ok(re.sub(r"\b(layer|supports)\b(\([^)]*\))?\s*", "", m.group(2))):
                        try:
                            sub = _resource_text(m.group(1), base)
                        except ImageError:
                            continue
                        if PAGE_URL:
                            sub_base = urllib.parse.urljoin(base if (base and "://" in base[:12]) else PAGE_URL, m.group(1))
                        else:
                            sub_base = base if m.group(1).startswith(("data:", "http")) else \
                                os.path.dirname(os.path.join(base or IMAGE_BASE_DIR, m.group(1)))
                        yield from _css_rules(sub, sub_base, depth + 1)
                continue
            cond = prelude[len(name):].strip()
            if (name == "@media" and _media_ok(cond)) or (name == "@supports" and _supports_ok(cond)) or \
                    (name == "@container" and _container_ok(cond)) or name in ("@layer", "@scope", "@document"):
                yield from _css_rules(block, base, depth)
            continue
        if prelude and block is not None:
            yield from _block_rules(prelude, block, base, depth)


def _add_stylesheet(text, base=None):
    rules = _css_rules(text, base)
    while True:
        try:
            selector, rule = next(rules)
        except StopIteration:
            break
        except Exception:                                    # broken CSS (or an @import that fails): keep what we have
            break
        if selector and rule:
            STYLES.setdefault(selector, {}).update(rule)


class Generic(Element):
    """Any tag this module doesn't know (<custom-tag>, <font>, <svg>...): an inline container that keeps
    its own tag name, so selectors and getElementsByTagName() can still find it."""
    tag = "unknown"


class meta(SelfClosingElement):
    tag = "meta"

    def __str__(self):
        return ""


class link(SelfClosingElement):
    """<link rel="stylesheet" href="style.css">: loads the stylesheet (a file next to the page, a data: URI
    or an http(s) URL). Other rel values (icon, preload...) are kept in the tree and ignored.
    `.sheet` holds the loaded CSS text and `.error` says why loading failed, if it did."""
    tag = "link"

    def __init__(self, parent=None, children=None, **attrs):
        super().__init__(parent, children, **attrs)
        self.sheet, self.error = None, None
        self.reload()

    def reload(self):
        self.sheet = self.error = None
        rel = str(self.attributes.get("rel") or "").lower().split()
        if "stylesheet" not in rel or self.has_attr("disabled") or not _media_ok(self.attributes.get("media")):
            return
        href = self.attributes.get("href")
        try:
            self.sheet = _resource_text(href)
        except ImageError as exc:
            self.error = str(exc)
            return
        if PAGE_URL:
            base = urllib.parse.urljoin(PAGE_URL, str(href))        # @import inside it is relative to the sheet
        else:
            base = None if str(href).startswith(("data:", "http")) else \
                os.path.dirname(os.path.join(IMAGE_BASE_DIR, str(href)))
        _add_stylesheet(self.sheet, base)
        top = self
        while top.parent is not None:
            top = top.parent
        top._compute_styles()                  # the new rules may affect anything on the page

    def _attribute_changed(self, name):
        if name in ("rel", "href", "media", "disabled"):
            self.reload()

    def __str__(self):
        return ""


# ------------------------------------------------------------ text blocks
class p(BlockElement):
    tag = "p"
    margin = 1


class Heading(BlockElement):
    margin = 1


class h1(Heading):
    tag = "h1"
    default_styles = {"font-weight": "bold", "text-decoration": "underline", "text-transform": "uppercase"}


class h2(Heading):
    tag = "h2"
    default_styles = {"font-weight": "bold", "text-decoration": "underline"}


class h3(Heading):
    tag = "h3"
    default_styles = {"font-weight": "bold"}


class h4(Heading):
    tag = "h4"
    default_styles = {"font-weight": "bold", "font-style": "italic"}


class h5(Heading):
    tag = "h5"
    default_styles = {"font-style": "italic"}


class h6(Heading):
    tag = "h6"
    default_styles = {"font-style": "italic", "color": "gray"}


class blockquote(BlockElement):
    tag = "blockquote"
    margin = 1
    default_styles = {"color": "gray", "font-style": "italic"}

    def _content(self):
        bar = apply_styles("│ ", {"color": "gray"})
        return indent_lines(self._inner().rstrip("\n"), bar)

    def _indent_width(self):
        return 2


class pre(BlockElement):
    tag = "pre"
    margin = 1
    default_styles = {"white-space": "pre"}

    def _content(self):
        return indent_lines(self._inner().rstrip("\n"), "    ")

    def _indent_width(self):
        return 4


# ------------------------------------------------------------- inline text & forms
class span(Element):
    tag = "span"


EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
URL_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.\-]*://\S+$")
TEXT_KINDS = ("text", "password", "email", "number", "tel", "url", "search")
BUTTON_KINDS = ("submit", "reset", "button")
INPUT_KINDS = TEXT_KINDS + BUTTON_KINDS + ("checkbox", "radio", "hidden")


def _squash(text) -> str:
    return re.sub(r"\s+", " ", str(text)).strip()


def _humanize(name) -> str:
    return _squash(re.sub(r"[_\-]+", " ", str(name))).capitalize()


def _num(value, cast):
    try:
        return cast(value)
    except (TypeError, ValueError):
        return None


def _is_disabled(el) -> bool:
    """Disabled itself, or inside a disabled <fieldset>."""
    node = el
    while node is not None:
        if node.has_attr("disabled") and (node is el or isinstance(node, fieldset)):
            return True
        node = node.parent
    return False


def _text_problem(el, value):
    """HTML5-style validation shared by <input> and <textarea>. Message or None."""
    a = el.attributes
    if not value:
        return "this field is required" if el.has_attr("required") else None
    minlen, maxlen = _num(a.get("minlength"), int), _num(a.get("maxlength"), int)
    if minlen is not None and len(value) < minlen:
        return f"enter at least {minlen} characters"
    if maxlen is not None and len(value) > maxlen:
        return f"enter at most {maxlen} characters"
    kind = el.kind
    if kind == "email" and not EMAIL_RE.match(value):
        return "enter a valid email address"
    if kind == "url" and not URL_RE.match(value):
        return "enter a valid URL, e.g. https://example.com"
    if kind == "number":
        number = _num(value, float)
        if number is None or not math.isfinite(number):
            return "enter a number"
        low, high = _num(a.get("min"), float), _num(a.get("max"), float)
        if low is not None and number < low:
            return f"must be at least {a['min']}"
        if high is not None and number > high:
            return f"must be at most {a['max']}"
    pattern = a.get("pattern")
    if pattern:
        try:
            matches = re.fullmatch(pattern, value) is not None
        except re.error:
            matches = True                         # a broken pattern shouldn't block the user
        if not matches:
            return a.get("title") or "doesn't match the required format"
    return None


# While the in-place form editor measures the page, every live field gets an invisible
# OSC marker in front of it. Markers are zero-width to visible()/wrap_line()/align_text(),
# so layout is unchanged, and afterwards they tell us the row/column each field landed on.
_MARKING = {"form": None}
FIELD_MARK_RE = re.compile(r"\x1b\]777;f(\d+)\x07")
MARK_RE = re.compile(r"\x1b\]777;([fse])(\d+)\x07")          # f: a field starts here, s/e: a clickable span starts / ends
OSC_RE = re.compile(r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)")


def _atomic(text):
    """Draw a field with non-breaking spaces so line wrapping never splits it in two.
    HTML.__str__ turns them back into ordinary spaces at the very end."""
    return text.replace(" ", "\u00a0")


def _mark(el, text):
    active = _MARKING["form"]
    if active is None or not text or _is_disabled(el) or el.has_attr("readonly"):
        return text
    if isinstance(el, img) or getattr(active, "_page_mode", False):     # whole-page sessions mark everything
        return f"\x1b]777;f{id(el)}\x07" + text
    node = el.parent
    while node is not None:
        if node is active:
            return f"\x1b]777;f{id(el)}\x07" + text
        node = node.parent
    return text


def _tab_index(el):
    try:
        return int(str(el.attributes.get("tabindex", "")).strip())
    except ValueError:
        return None


def _css_dim(el, prop):
    """`width` / `height` from CSS as terminal cells (px, %, vh, plain numbers), or None for auto."""
    value = el.styles.get(prop)
    if value is None:
        return None
    width, height = el.container_size()
    try:
        size = div._size(value, width if prop == "width" else height)
    except (ValueError, TypeError):
        return None
    return size or None


def _fit(text, width, align="left"):
    """Pad or cut `text` (which may hold ANSI colors) to exactly `width` cells."""
    if visible_len(text) > width:
        text = _split_visible(text, width)[0] + ("\033[0m" if "\033[" in text else "")
    return align_text(text, width, align if align in ("left", "right", "center") else "left")


def _is_hidden(el) -> bool:
    """`display: none` on the element or any ancestor."""
    node = el
    while node is not None:
        if node.styles.get("display") == "none":
            return True
        node = node.parent
    return False


def _pt_color(value):
    try:
        r, g, b = (max(0, min(255, int(float(part)))) for part in Text.parse_color(str(value)).split(";"))
    except (ValueError, TypeError):
        return None
    return f"#{r:02x}{g:02x}{b:02x}"


def _pt_style(styles) -> str:
    """CSS -> prompt_toolkit style string, so the live editors match the page."""
    parts = []
    fg = _pt_color(styles["color"]) if "color" in styles else None
    bg = _pt_color(styles["background"]) if "background" in styles else None
    if fg:
        parts.append(f"fg:{fg}")
    if bg:
        parts.append(f"bg:{bg}")
    if styles.get("font-weight") in ("bold", "bolder", "600", "700", "800", "900"):
        parts.append("bold")
    if styles.get("font-style") in ("italic", "oblique"):
        parts.append("italic")
    decoration = str(styles.get("text-decoration", ""))
    if "underline" in decoration:
        parts.append("underline")
    if "line-through" in decoration or "strikethrough" in decoration:
        parts.append("strike")
    return " ".join(parts)


class label(Element):
    """Caption for a form control. Link it with ``for`` (matching the control's id) or wrap the control."""
    tag = "label"

    def __init__(self, parent=None, children=None, **attrs):
        if "for_" in attrs:                       # `for` is a Python keyword
            attrs["for"] = attrs.pop("for_")
        super().__init__(parent, children, **attrs)

    def _label_control(self):
        """The control this label is for: the element named by `for`, else the first one inside it."""
        target = self.attributes.get("for")
        if target:
            return (self.ownerDocument or self).getElementById(target)
        return next((e for e in self.walk() if isinstance(e, (input_, select, textarea, button))), None)

    def __str__(self):
        text = super().__str__()
        width = _css_dim(self, "width")              # like inline-block: pads short labels so columns line up,
        if width:                                    # but never cuts a long label short
            align = self.styles.get("text-align", "left")
            text = align_text(text, width, align if align in ("left", "right", "center") else "left")
        if _MARKING["form"] is not None and text.strip() and self._label_control() is not None:
            return f"\x1b]777;s{id(self)}\x07{text}\x1b]777;e{id(self)}\x07"     # clicking a label clicks its control
        return text

    def caption(self) -> str:
        """The label's own text, without the text of any control nested inside it."""
        parts = []

        def collect(node):
            for child in node.children:
                if isinstance(child, Text):
                    parts.append(child.text)
                elif isinstance(child, (input_, select, button, textarea)):
                    continue
                else:
                    collect(child)

        collect(self)
        return _squash("".join(parts))


class button(Element):
    tag = "button"
    default_styles = {"font-weight": "bold"}

    @property
    def kind(self):
        k = str(self.attributes.get("type") or "submit").lower()
        return k if k in BUTTON_KINDS else "submit"

    def caption(self) -> str:
        return _squash(self.text_content()) or _humanize(self.kind)

    def _render(self):
        inner = Element.__str__(self)
        width = _css_dim(self, "width")
        if width:
            inner = _fit(inner, max(width - 4, 1), self.styles.get("text-align", "center"))
        return apply_styles("[ ", self.styles) + inner + apply_styles(" ]", self.styles)

    def __str__(self):
        return _mark(self, _atomic(self._render()))


class input_(SelfClosingElement):
    tag = "input"

    def __init__(self, parent=None, children=None, **attrs):
        super().__init__(parent, children, **attrs)
        self.reset()

    # -- state ----------------------------------------------------------
    @property
    def kind(self):
        k = str(self.attributes.get("type") or "text").lower()
        return k if k in INPUT_KINDS else "text"

    def reset(self):
        self.value = str(self.attributes.get("value") or "")
        self.checked = self.has_attr("checked")

    def get_state(self):
        return (self.value, self.checked)

    def set_state(self, state):
        self.value, self.checked = state

    def caption(self) -> str:                      # text shown on submit/reset/button inputs
        default = {"submit": "Submit", "reset": "Reset"}.get(self.kind, "Button")
        return _squash(self.attributes.get("value") or default)

    def problem(self, value):
        return _text_problem(self, value)

    # -- rendering (pure: never prompts) --------------------------------
    def __str__(self):
        return _mark(self, _atomic(self._render()))

    def _render(self):
        kind = self.kind
        styles = self.styles
        if _is_disabled(self):
            styles = styles | {"font-weight": "dim"}
        if kind == "hidden":
            return ""
        if kind == "checkbox":
            return apply_styles("[x]" if self.checked else "[ ]", styles)
        if kind == "radio":
            return apply_styles("(•)" if self.checked else "( )", styles)
        width = _css_dim(self, "width")                    # CSS width = total cells, brackets included
        if kind in BUTTON_KINDS:
            text = self.caption()
            if width:
                text = _fit(text, max(width - 4, 1), self.styles.get("text-align", "center"))
            return apply_styles(f"[ {text} ]", styles)

        shown = "*" * len(self.value) if kind == "password" else self.value
        if not shown and self.attributes.get("placeholder"):
            shown = str(self.attributes["placeholder"])
            styles = styles | {"font-weight": "dim"}
        if width:
            inner = max(width - 1, 2)
            while shown and _display_width(shown) > inner - 1:
                shown = shown[1:]                      # too long for the box: show the end of it
        else:
            size = _num(self.attributes.get("size"), int) or 15
            inner = max(size, _display_width(shown) + 2)
        pad = inner - _display_width(shown) - 1
        return apply_styles(f"[{shown}{' ' * pad}]", styles)


class option(Element):
    tag = "option"

    def caption(self) -> str:
        return _squash(self.text_content())

    @property
    def value(self):
        v = self.attributes.get("value")
        return self.caption() if v is None else str(v)


class select(Element):
    tag = "select"

    def __init__(self, parent=None, children=None, **attrs):
        super().__init__(parent, children, **attrs)
        self.reset()

    def options(self):
        return [c for c in self.children if isinstance(c, option)]

    def reset(self):
        self.index = next((i for i, o in enumerate(self.options()) if o.has_attr("selected")), 0)

    def get_state(self):
        return (self.index,)

    def set_state(self, state):
        (self.index,) = state

    def selected(self):
        opts = self.options()
        return opts[self.index] if 0 <= self.index < len(opts) else None

    @property
    def value(self):
        chosen = self.selected()
        return chosen.value if chosen else ""

    @value.setter
    def value(self, wanted):
        for i, opt in enumerate(self.options()):
            if opt.value == str(wanted):
                self.index = i
                return

    @property
    def selectedIndex(self):
        return self.index if self.options() else -1

    @selectedIndex.setter
    def selectedIndex(self, index):
        if 0 <= index < len(self.options()):
            self.index = index

    def __str__(self):
        return _mark(self, _atomic(self._render()))

    def _render(self):
        chosen = self.selected()
        text = chosen.caption() if chosen else "Select..."
        widest = max([_display_width(o.caption()) for o in self.options()] + [_display_width(text)])
        css_width = _css_dim(self, "width")
        if css_width:
            widest = max(css_width - 6, 1)
        text = _fit(text, widest)                          # like a browser: as wide as the longest option
        return apply_styles(f"[ {text} ▾ ]", self.styles)


class textarea(BlockElement):
    """Multi-line text field. Its initial value is the text between the tags."""
    tag = "textarea"
    kind = "textarea"

    def __init__(self, parent=None, children=None, **attrs):
        super().__init__(parent, children, **attrs)
        self.reset()

    def reset(self):
        text = self.text_content().replace("\r\n", "\n")
        self.value = text[1:] if text.startswith("\n") else text      # HTML drops one leading newline

    def get_state(self):
        return (self.value,)

    def set_state(self, state):
        (self.value,) = state

    def problem(self, value):
        return _text_problem(self, value)

    def _content(self):
        a = self.attributes
        rows = _css_dim(self, "height") or _num(a.get("rows"), int) or 3
        cols = min(_css_dim(self, "width") or _num(a.get("cols"), int) or 30, max(self.avail_width() - 2, 4))
        styles = self.styles | ({"font-weight": "dim"} if _is_disabled(self) else {})
        text = self.value
        if not text and a.get("placeholder"):
            text, styles = str(a["placeholder"]), styles | {"font-weight": "dim"}
        lines = [piece for raw in text.split("\n") for piece in wrap_line(raw, cols)]
        shown = lines[:rows] + [""] * max(rows - len(lines), 0)
        if len(lines) > rows:
            shown[-1] = visible(shown[-1])[:cols - 1] + "…"          # more text than fits
        body = ["│" + align_text(apply_styles(ln, styles), cols) + "│" for ln in shown]
        self._box = (cols, rows)
        return "\n".join([_mark(self, "┌" + "─" * cols + "┐"), *body, "└" + "─" * cols + "┘"])


class legend(Element):
    tag = "legend"

    def caption(self) -> str:
        return _squash(self.text_content())


class fieldset(BlockElement):
    """Boxed group of controls with an optional <legend> title. `disabled` disables everything inside.
    CSS: width (px, %, cells), background, plus the usual text styles for what's inside."""
    tag = "fieldset"
    margin = 1

    def _outer_width(self):
        """Cells available to this box: the container minus what enclosing boxes use."""
        used, node = 0, self.parent
        while node is not None and not isinstance(node, div):
            if isinstance(node, BlockElement):
                used += node._indent_width()
            node = node.parent
        return max(self.container_size()[0] - used, 1)

    def _box_width(self):
        outer = self._outer_width()
        wanted = _css_dim(self, "width")
        return max(min(wanted, outer), 6) if wanted else outer

    def _indent_width(self):
        return self._outer_width() - self._box_width() + 4     # border + padding, and any width it doesn't use

    def _rendered_children(self):
        return [c for c in super()._rendered_children() if not isinstance(c, legend)]

    def legend_text(self) -> str:
        return next((c.caption() for c in self.children if isinstance(c, legend)), "")

    def _content(self):
        inner = self._inner().rstrip("\n")
        width = self.avail_width()
        total = width + 4
        bg = self.styles.get("background")
        fill = (lambda n: apply_styles(" " * n, {"background": bg}) if bg and n > 0 else " " * max(n, 0))
        title = self.legend_text()[: max(total - 6, 0)]
        if title:
            top = "┌─ " + title + " "
            top += "─" * max(total - len(top) - 1, 0) + "┐"
        else:
            top = "┌" + "─" * (total - 2) + "┐"
        lines = [top]
        for line in (inner.split("\n") if inner else [""]):
            lines.append("│" + fill(1) + line + fill(width - visible_len(line)) + fill(1) + "│")
        lines.append("└" + "─" * (total - 2) + "┘")
        return "\n".join(lines)


# ------------------------------------------------- prompt_toolkit plumbing
_ValidatorBase = Validator if _HAS_PT else object


class _FieldValidator(_ValidatorBase):
    """Wraps `check(text) -> message | None`; the message shows under the prompt and blocks Enter."""

    def __init__(self, check):
        self.check = check

    def validate(self, document):
        problem = self.check(document.text)
        if problem:
            raise ValidationError(message=problem, cursor_position=len(document.text))


def _ask_message(caption, required=False, styles=None, hint=""):
    text = apply_styles(caption, {"font-weight": "bold"} | (styles or {}))
    if required:
        text += " " + apply_styles("*", {"color": "red"})
    if hint:
        text += " " + apply_styles(hint, {"font-weight": "dim"})
    return ANSI(text + ": ")


def _focus_next(_buffer=None):
    get_app().layout.focus_next()
    return True                                    # keep the text (TextArea accept_handler contract)


class _Step:
    """One field of a form. Two front ends share it:

    * prompt mode:  ask() / shown()
    * tab mode:     make_widget() / load() / store() / check() / row()
    """

    def __init__(self, caption, anchor, required=False, styles=None, group=""):
        self.caption, self.anchor, self.required = caption, anchor, required
        self.styles, self.group = styles or {}, group
        self.widget = None

    def label_width(self) -> int:
        return _display_width(self.caption) + (2 if self.required else 0) + 2

    def label(self):
        return _ask_message(self.caption, self.required, self.styles)

    def row(self, label_w):
        return VSplit([Label(self.label(), width=label_w), self.widget])


class _TextStep(_Step):
    """<input type=text|password|email|...> and <textarea>."""

    def __init__(self, el, caption, styles, group=""):
        super().__init__(caption, el, el.has_attr("required"), styles, group)
        self.el = el

    # -- prompt mode
    def ask(self, session):
        el = self.el
        multiline = el.kind == "textarea"
        el.value = session.prompt(
            _ask_message(self.caption, self.required, self.styles, "(Esc, then Enter to finish)" if multiline else ""),
            default=el.value,
            is_password=el.kind == "password",
            multiline=multiline,
            placeholder=str(el.attributes.get("placeholder") or "") or None,
            validator=_FieldValidator(el.problem),
            validate_while_typing=False,
        )

    def shown(self):
        value = self.el.value
        if self.el.kind == "password":
            return "*" * len(value)
        return visible(value).replace("\n", " ⏎ ")

    # -- tab mode
    def make_widget(self):
        el = self.el
        multiline = el.kind == "textarea"
        holder, processors = [], []
        placeholder = str(el.attributes.get("placeholder") or "")
        if placeholder:
            processors.append(ConditionalProcessor(
                AfterInput(placeholder, style="class:placeholder"),
                Condition(lambda: not holder[0].text)))
        width = _num(el.attributes.get("cols" if multiline else "size"), int)
        self.widget = TextArea(
            text=el.value,
            multiline=multiline,
            wrap_lines=multiline,
            password=el.kind == "password",
            height=(_num(el.attributes.get("rows"), int) or 3) if multiline else 1,
            width=width,
            accept_handler=None if multiline else _focus_next,   # Enter = next field (single-line)
            input_processors=processors or None,
            style=("class:field " + _pt_style(el.styles)).strip(),
        )
        holder.append(self.widget)

    def load(self):
        self.widget.text = self.el.value

    def store(self):
        self.el.value = self.widget.text

    def check(self):
        return self.el.problem(self.widget.text)


class _CheckStep(_Step):
    def __init__(self, el, caption, styles, group=""):
        super().__init__(caption, el, el.has_attr("required"), styles, group)
        self.el = el

    def _problem(self, text):
        answer = text.strip().lower()
        if answer not in ("y", "yes", "n", "no"):
            return "answer y or n"
        if self.required and answer in ("n", "no"):
            return "this box must be ticked"
        return None

    def ask(self, session):
        answer = session.prompt(
            _ask_message(self.caption, self.required, self.styles, "(y/n)"),
            default="y" if self.el.checked else "n",
            validator=_FieldValidator(self._problem),
            validate_while_typing=False,
        )
        self.el.checked = answer.strip().lower() in ("y", "yes")

    def shown(self):
        return "yes" if self.el.checked else "no"

    def make_widget(self):
        self.widget = Checkbox(text=self.caption + (" *" if self.required else ""), checked=self.el.checked)

    def load(self):
        self.widget.checked = self.el.checked

    def store(self):
        self.el.checked = bool(self.widget.checked)

    def check(self):
        return "this box must be ticked" if self.required and not self.widget.checked else None

    def row(self, label_w):
        return VSplit([Window(width=label_w, height=1), self.widget])


class _ChoiceStep(_Step):
    """Radio groups and <select>. get() -> index | None, put(index | None)."""

    def __init__(self, caption, anchor, options, get, put, required=False, styles=None, group=""):
        super().__init__(caption, anchor, required, styles, group)
        self.options, self.get, self.put = options, get, put

    # -- prompt mode
    def _resolve(self, text):
        """None = blank, -1 = not understood, otherwise an option index."""
        text = text.strip()
        if not text:
            return None
        if text.isdigit():
            index = int(text) - 1
            return index if 0 <= index < len(self.options) else -1
        low = text.lower()
        for i, opt in enumerate(self.options):
            if opt.lower() == low:
                return i
        hits = [i for i, opt in enumerate(self.options) if opt.lower().startswith(low)]
        return hits[0] if len(hits) == 1 else -1

    def _problem(self, text):
        picked = self._resolve(text)
        if picked is None:
            return "choose one of the options" if self.required and self.get() is None else None
        if picked == -1:
            return f"type a number from 1 to {len(self.options)}, or an option name"
        return None

    def ask(self, session):
        current = self.get()
        lines = [
            f"  {'●' if i == current else '○'} {i + 1}) {visible(opt)}"
            for i, opt in enumerate(self.options)
        ]
        print_formatted_text(ANSI("\n".join(lines)))
        hint = f"[{visible(self.options[current])}]" if current is not None else "(number or name)"
        text = session.prompt(
            _ask_message(self.caption, self.required, self.styles, hint),
            completer=WordCompleter(self.options, ignore_case=True, sentence=True),
            complete_while_typing=True,
            validator=_FieldValidator(self._problem),
            validate_while_typing=False,
        )
        picked = self._resolve(text)
        if picked is not None and picked >= 0:
            self.put(picked)

    def shown(self):
        current = self.get()
        return visible(self.options[current]) if current is not None else "—"

    # -- tab mode
    def make_widget(self):
        self.widget = RadioList(values=[(i, visible(opt)) for i, opt in enumerate(self.options)])

    def load(self):
        current = self.get()
        self.widget.current_value = current            # None = nothing picked yet
        if current is not None and hasattr(self.widget, "_selected_index"):
            self.widget._selected_index = current      # put the cursor on it

    def store(self):
        self.put(self.widget.current_value)

    def check(self):
        if self.required and self.widget.current_value is None:
            return "choose one of the options"
        return None


def _print_review(steps):
    width = max(len(s.caption) for s in steps)
    lines = ["", apply_styles("Review", {"font-weight": "bold"})]
    for n, step in enumerate(steps, 1):
        lines.append(f"  {n}. {step.caption.ljust(width)}  {step.shown()}")
    print_formatted_text(ANSI("\n".join(lines)))


def _review_problem(text, count):
    answer = text.strip().lower()
    if answer in ("", "y", "yes", "c", "cancel", "r", "reset"):
        return None
    if answer.isdigit() and 1 <= int(answer) <= count:
        return None
    return f"press Enter to submit, 1-{count} to edit a field, r to reset, c to cancel"


class strong(Element):
    tag = "strong"
    default_styles = {"font-weight": "bold"}


class b(strong):
    tag = "b"


class em(Element):
    tag = "em"
    default_styles = {"font-style": "italic"}


class i(em):
    tag = "i"


class cite(Element):
    tag = "cite"
    default_styles = {"font-style": "italic"}


class u(Element):
    tag = "u"
    default_styles = {"text-decoration": "underline"}


class ins(Element):
    tag = "ins"
    default_styles = {"text-decoration": "underline"}


class s(Element):
    tag = "s"
    default_styles = {"text-decoration": "strikethrough"}


class del_(Element):
    tag = "del"
    default_styles = {"text-decoration": "strikethrough"}


class small(Element):
    tag = "small"
    default_styles = {"font-weight": "dim"}


class mark(Element):
    tag = "mark"
    default_styles = {"background": "yellow", "color": "black"}


class code(Element):
    tag = "code"
    default_styles = {"background": "#3C3C3C", "color": "#F0F0F0"}


class kbd(Element):
    tag = "kbd"
    default_styles = {"background": "#3C3C3C", "color": "#F0F0F0", "font-weight": "bold"}


class sub(Element):
    tag = "sub"
    default_styles = {"vertical-align": "sub"}


class sup(Element):
    tag = "sup"
    default_styles = {"vertical-align": "super"}


class q(Element):
    tag = "q"

    def __str__(self):
        return "“" + super().__str__() + "”"


class a(Element):
    tag = "a"
    default_styles = {"color": "#0000EE", "text-decoration": "underline"}

    def __str__(self):
        href = self.attributes.get("href", "#")
        body = super().__str__()
        if _MARKING["form"] is not None:                 # a browser is measuring the page: mark the clickable span
            tab_index = _tab_index(self)
            if (("href" in self.attributes and not _is_hidden(self))
                    and not (tab_index is not None and tab_index >= 0 and not _is_hidden(self))):
                return f"\x1b]777;s{id(self)}\x07{body}\x1b]777;e{id(self)}\x07"
            return body
        if not ANSI_OK:
            return f"{body} ({href})" if href and href != "#" else body
        bg_color = _safe_color(self.styles["background"]) if self.styles.get("background") else None
        if bg_color:
            return f"\033[48;2;{bg_color}m\033]8;;{href}\033\\{body}\033]8;;\033\\\033[0m"
        return f"\033]8;;{href}\033\\{body}\033]8;;\033\\"


# ------------------------------------------------------ self-closing tags
class br(SelfClosingElement):
    tag = "br"

    def __str__(self):
        return "\n"


class hr(SelfClosingElement):
    tag = "hr"

    def __str__(self):
        char = HR_CHARS.get(self.styles.get("height"), "─")
        width = self.styles.get("width")
        full = self.container_size()[0]
        if width == "half":
            count = full // 2
        elif width == "quarter":
            count = full // 4
        elif isinstance(width, int):
            count = min(width, full)
        else:
            count = full
        return apply_styles("\n" + char * count + "\n", self.styles)


_CSS_NO_LENGTH = {"auto", "inherit", "initial", "unset", "revert", "none", "normal", "fit-content", "max-content",
                  "min-content", "stretch", "-webkit-fill-available", "fill-available", "intrinsic"}
_LEN_UNITS = {"": 1.0, "px": 1 / 16, "rem": 1.0, "em": 1.0, "ch": 1.0, "ex": 1.0, "pt": 1 / 12, "pc": 1.0,
              "cm": 2.4, "mm": 0.24, "in": 6.0, "q": 0.06, "lh": 1.0, "rlh": 1.0}
_LEN_TOKEN = re.compile(r"\s*(?:(?P<num>[0-9]*\.?[0-9]+(?:e[+-]?[0-9]+)?)(?P<unit>%|[a-z]+)?|(?P<fn>[a-z-]+)\(|(?P<op>[()+\-*/,]))")


class _LengthParser:
    """Evaluates a CSS length expression to terminal cells (16px = 1 cell, as the rest of the renderer assumes)."""

    def __init__(self, text, available):
        self.text, self.pos, self.available = text, 0, available or 0
        self.tokens = []
        i = 0
        while i < len(text):
            if text[i].isspace():
                i += 1
                continue
            m = _LEN_TOKEN.match(text, i)
            if not m or m.end() == i:
                raise ValueError(text)
            self.tokens.append(m)
            i = m.end()

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self):
        tok = self.peek()
        self.pos += 1
        return tok

    def op(self, ch):
        tok = self.peek()
        if tok is not None and tok.group("op") == ch:
            self.pos += 1
            return True
        return False

    def evaluate(self):
        value = self.expr()
        if self.peek() is not None:
            raise ValueError(self.text)
        return value

    def expr(self):
        value = self.term()
        while True:
            if self.op("+"):
                value += self.term()
            elif self.op("-"):
                value -= self.term()
            else:
                return value

    def term(self):
        value = self.factor()
        while True:
            if self.op("*"):
                value *= self.factor()
            elif self.op("/"):
                value /= self.factor()
            else:
                return value

    def factor(self):
        if self.op("-"):
            return -self.factor()
        if self.op("+"):
            return self.factor()
        if self.op("("):
            value = self.expr()
            if not self.op(")"):
                raise ValueError(self.text)
            return value
        tok = self.take()
        if tok is None:
            raise ValueError(self.text)
        if tok.group("fn"):
            name = tok.group("fn").lstrip("-")
            name = name.split("-", 1)[-1] if name.startswith(("webkit-", "moz-")) else name
            args = [self.expr()]
            while self.op(","):
                args.append(self.expr())
            if not self.op(")"):
                raise ValueError(self.text)
            if name == "calc" and len(args) == 1:
                return args[0]
            if name == "min":
                return min(args)
            if name == "max":
                return max(args)
            if name == "clamp" and len(args) == 3:
                return max(args[0], min(args[1], args[2]))
            raise ValueError(name)                               # var(), env(), attr() ... are unknown here
        if tok.group("num") is None:
            raise ValueError(self.text)
        number, unit = float(tok.group("num")), tok.group("unit") or ""
        if unit == "%":
            return self.available * number / 100
        if unit in ("vh", "svh", "lvh", "dvh"):
            return VIEWPORT_H * number / 100
        if unit in ("vw", "svw", "lvw", "dvw"):
            return WIDTH * number / 100
        if unit == "vmin":
            return min(VIEWPORT_H, WIDTH) * number / 100
        if unit == "vmax":
            return max(VIEWPORT_H, WIDTH) * number / 100
        if unit in _LEN_UNITS:
            return number * _LEN_UNITS[unit]
        raise ValueError(unit)


class div(BlockElement):
    tag = "div"
    _inner_w = WIDTH
    _inner_h = VIEWPORT_H
    _box_w = WIDTH

    @staticmethod
    def _size(value, available):
        """A CSS length as terminal cells, or None for auto / anything that can't be worked out.
        Handles numbers (cells), px / rem / em / ch / pt, %, vw / vh / vmin / vmax, and calc() / min() / max() / clamp()."""
        if value is None:
            return None
        if isinstance(value, (int, float)):
            return max(min(int(value), 2000), 0) if value == value and abs(value) != float("inf") else None
        text = str(value).strip().lower()
        if not text or text in _CSS_NO_LENGTH:
            return None
        try:
            cells = _LengthParser(text, available).evaluate()
        except (ValueError, ZeroDivisionError, OverflowError, TypeError, RecursionError):
            return None
        if cells != cells:                                      # NaN
            return None
        cells = min(cells, 2000.0)                              # absurd sizes (1e999, infinity) are capped, not fatal
        return max(round(cells), 1) if cells > 0.05 else 0

    def _align_of(self, child):
        own = child.styles.get("align-self", "auto") if isinstance(child, Element) else "auto"
        if own == "auto":
            own = self.styles.get("align-items", "stretch")
        return ALIGN.get(own, "stretch")

    def _align(self):
        return self.parent._align_of(self) if isinstance(self.parent, div) else "stretch"

    @staticmethod
    def _is_item(child):
        if isinstance(child, (BlockElement, hr)):
            return True
        return isinstance(child, Element) and (
            "align-self" in child.attributes.get("style", {}) or child.styles.get("display") == "block")

    def _items(self):
        items, run = [], []
        run_align = ALIGN.get(self.styles.get("align-items", "stretch"), "stretch")
        wrap = self.styles.get("white-space") != "pre"

        def flush():
            text = "".join(str(c) for c in run)
            run.clear()
            if not visible(text).strip():
                return
            if text.endswith("\n"):
                text = text[:-1]
            lines = text.split("\n")
            if wrap:
                lines = [w for ln in lines for w in wrap_line(ln, self._inner_w)]
            items.append((lines, max(visible_len(ln) for ln in lines), run_align))

        for child in self._rendered_children():
            if not self._is_item(child):
                run.append(child)
                continue
            flush()
            raw = _render_child(child)
            raw = raw.strip("\n") if isinstance(child, hr) else (raw[:-1] if raw.endswith("\n") else raw)
            lines = raw.split("\n")
            width = child._box_w if isinstance(child, div) else max(visible_len(ln) for ln in lines)
            items.append((lines, width, self._align_of(child)))
        flush()
        return items

    def __str__(self):
        cw, ch = self.container_size()
        w = self._size(self.styles.get("width"), cw)
        h = self._size(self.styles.get("height"), ch)
        align = self._align()

        self._inner_w = w if w is not None else cw
        self._inner_h = h if h is not None else ch
        items = self._items()

        if w is None:
            natural = max((iw for _, iw, _ in items), default=0)
            w = cw if align == "stretch" else min(natural, cw)
        self._box_w = w

        bg = self.styles.get("background")

        def fill(n):
            if n <= 0:
                return ""
            return apply_styles(" " * n, {"background": bg}) if bg else " " * n

        body = []
        for lines, iw, a in items:
            pad = {"center": (w - iw) // 2, "end": w - iw}.get(a, 0)
            body.extend(fill(pad) + ln for ln in lines)

        if h is not None:
            extra = h - len(body)
            if extra < 0:
                body = body[:h]
            else:
                mode = ALIGN.get(self.styles.get("justify-content", "start"), "start")
                top = {"center": extra // 2, "end": extra}.get(mode, 0)
                body = [""] * top + body + [""] * (extra - top)

        if bg:
            body = [ln + fill(w - visible_len(ln)) for ln in body]
        rendered = "\n".join(body)
        if _MARKING["form"] is not None:
            tab_index = _tab_index(self)
            if tab_index is not None and tab_index >= 0 and not _is_hidden(self) and visible(rendered):
                rendered = f"\x1b]777;s{id(self)}\x07{rendered}\x1b]777;e{id(self)}\x07"
        return rendered + "\n" if body else ""


def _container_tag(name, **extra):
    return type(name, (div,), {"tag": name, **extra})


body = _container_tag("body")
section = _container_tag("section")
article = _container_tag("article")
header = _container_tag("header")
footer = _container_tag("footer")
nav = _container_tag("nav")
main = _container_tag("main")
aside = _container_tag("aside")


# ------------------------------------------------------------------ images
# <img src="..."> is drawn on the page as a small button, [image: alt]. While a page is being
# edited (HTML.interact) it can be focused like any field; Enter / Space / a click opens the
# picture full screen, drawn with coloured half-block characters, and any key goes back.
# Needs Pillow (pip install pillow). src can be a file (relative to the page, see
# IMAGE_BASE_DIR), a data: URI, or an http(s) URL.
IMAGE_BASE_DIR = os.getcwd()          # main() sets this to the folder of the page being shown
_IMAGE_CACHE = {}


class ImageError(Exception):
    """Something the user can fix: a missing file, Pillow not installed..."""


def _image_bytes(src):
    if not str(src or "").strip():
        raise ImageError("this <img> has no src")
    return _resource_bytes(src)


def _load_image(src):
    """The picture as a Pillow RGBA image (cached)."""
    key = (PAGE_URL or IMAGE_BASE_DIR, src)
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    try:
        from PIL import Image
    except ImportError:
        raise ImageError("Pillow is needed to show images:  pip install pillow")
    data = _image_bytes(src)
    try:
        image = Image.open(io.BytesIO(data))
        image.load()
        image = image.convert("RGBA")
    except Exception as exc:
        raise ImageError(f"couldn't read {src} as an image ({exc})")
    _IMAGE_CACHE[key] = image
    return image


def _render_image(src, cols, rows):
    """Draw the picture in at most cols x rows cells.

    Each cell shows two pixels with a half block: the top pixel is the foreground colour, the
    bottom one the background colour (24-bit colour). Transparency is drawn as black.
    """
    image = _load_image(src)                  # raises ImageError (not ImportError) if Pillow is missing
    from PIL import Image
    cols, rows = max(cols, 1), max(rows, 1)
    scale = min(cols / image.width, rows * 2 / image.height)
    width = max(1, min(cols, round(image.width * scale)))
    height = max(2, min(rows * 2, round(image.height * scale)))
    height += height % 2
    resample = getattr(getattr(Image, "Resampling", Image), "LANCZOS")
    small = image.resize((width, height), resample)
    flat = Image.new("RGBA", small.size, (0, 0, 0, 255))
    flat.alpha_composite(small)
    pixels = flat.convert("RGB").load()
    lines = []
    for y in range(0, height, 2):
        cells, last = [], None
        for x in range(width):
            (r1, g1, b1), (r2, g2, b2) = pixels[x, y], pixels[x, y + 1]
            code = f"\033[38;2;{r1};{g1};{b1};48;2;{r2};{g2};{b2}m"
            cells.append(("" if code == last else code) + "▀")
            last = code
        lines.append("".join(cells) + "\033[0m")
    return lines


def _image_screen(el, cols, rows):
    """The whole alternate screen for an <img>: the picture centred, and a caption on the last row."""
    src = el.attributes.get("src")
    caption = _squash(el.attributes.get("alt") or src or "image")
    try:
        lines = _render_image(src, cols, rows - 1)
    except ImageError as exc:
        lines = []
        for part in ("Can't show this image:", str(exc)):
            lines += [f"\033[31m{ln}\033[0m" for ln in wrap_line(part, max(cols - 4, 10))]
    top = max((rows - 1 - len(lines)) // 2, 0)
    body = [""] * top + [" " * max((cols - visible_len(ln)) // 2, 0) + ln for ln in lines]
    body += [""] * max(rows - 1 - len(body), 0)
    footer = f"{caption} - press any key to return"[:cols].center(cols)
    return "\n".join(body[:rows - 1] + [f"\033[38;5;245m{footer}\033[0m"])


def _non_keys():
    """Things that arrive through the key processor but aren't key presses."""
    names = ("Vt100MouseEvent", "WindowsMouseEvent", "CPRResponse", "ScrollUp", "ScrollDown", "BracketedPaste")
    return tuple(getattr(Keys, name) for name in names if hasattr(Keys, name))


class img(SelfClosingElement):
    """An image. On a page being edited it is a button: Enter / Space / click shows it full screen."""
    tag = "img"

    def _render(self):
        alt = self.attributes.get("alt") or self.attributes.get("src") or self.attributes.get("id", "image")
        return apply_styles(f"[image: {_squash(alt)}]", self.styles)

    def __str__(self):
        return _mark(self, _atomic(self._render()))



# ------------------------------------------------------------------ <video> and <audio>
class MediaElement(Element):
    """<video> / <audio>: drawn as a button. In the browser, Enter / click plays it full screen."""
    kind = "video"

    def sources(self):
        """[(address, mime type)] from the src attribute and <source> children, in page order."""
        found = []
        if self.attributes.get("src"):
            found.append((str(self.attributes["src"]), str(self.attributes.get("type") or "")))
        for child in self.walk():
            if child is not self and getattr(child, "tag", "") == "source" and child.attributes.get("src"):
                found.append((str(child.attributes["src"]), str(child.attributes.get("type") or "")))
        return found

    def _label(self):
        name = (self.attributes.get("title") or self.attributes.get("aria-label") or self.attributes.get("id") or "")
        if not name:
            src = (self.sources() or [("", "")])[0][0]
            name = urllib.parse.unquote(src.split("?")[0].rsplit("/", 1)[-1]) or self.kind
        return _squash(str(name))

    def _render(self):
        return apply_styles(f"[{self.kind}: {self._label()}]", self.styles)

    def __str__(self):
        return _mark(self, _atomic(self._render()))


class video(MediaElement):
    tag = "video"
    kind = "video"


class audio(MediaElement):
    tag = "audio"
    kind = "audio"


# ------------------------------------------------------------------ lists
class ListBase(BlockElement):
    @property
    def margin(self):
        return 0 if isinstance(self.parent, li) else 1


class ul(ListBase):
    tag = "ul"


class ol(ListBase):
    tag = "ol"


class li(BlockElement):
    tag = "li"

    def _marker(self):
        if isinstance(self.parent, ol):
            items = [c for c in self.parent.children if isinstance(c, li)]
            start = int(self.parent.attributes.get("start", 1))
            return f"{start + items.index(self)}. "
        depth = 0
        node = self.parent
        while node is not None:
            depth += isinstance(node, ul)
            node = node.parent
        return BULLETS[max(depth - 1, 0) % len(BULLETS)] + " "

    def _content(self):
        marker = self._marker()
        lines = self._inner().rstrip("\n").split("\n")
        first = apply_styles(marker, self.styles) + lines[0]
        rest = [" " * len(marker) + line for line in lines[1:]]
        return "\n".join([first] + rest)

    def _indent_width(self):
        return len(self._marker())


class dl(BlockElement):
    tag = "dl"
    margin = 1


class dt(BlockElement):
    tag = "dt"
    default_styles = {"font-weight": "bold"}


class dd(BlockElement):
    tag = "dd"

    def _content(self):
        return indent_lines(self._inner().rstrip("\n"), "    ")

    def _indent_width(self):
        return 4


# ----------------------------------------------------------------- tables
class caption(BlockElement):
    tag = "caption"
    default_styles = {"font-style": "italic"}


class tr(Element):
    tag = "tr"


class thead(Element):
    tag = "thead"


class tbody(Element):
    tag = "tbody"


class tfoot(Element):
    tag = "tfoot"


class th(Element):
    tag = "th"
    default_styles = {"font-weight": "bold", "text-align": "center"}


class td(Element):
    tag = "td"


class table(BlockElement):
    tag = "table"
    margin = 1

    def _rows(self):
        for child in self.children:
            if isinstance(child, tr):
                yield child, False
            elif isinstance(child, (thead, tbody, tfoot)):
                for row in child.children:
                    if isinstance(row, tr):
                        yield row, isinstance(child, thead)

    def _content(self):
        rows = []
        for row, in_head in self._rows():
            cells = [c for c in row.children if isinstance(c, (td, th))]
            if not cells:
                continue
            rows.append((
                [str(c).strip("\n").split("\n") for c in cells],
                [c.styles.get("text-align", "left") for c in cells],
                in_head or all(isinstance(c, th) for c in cells),
            ))
        if not rows:
            return ""

        ncols = max(len(cells) for cells, _, _ in rows)
        widths = [0] * ncols
        for cells, _, _ in rows:
            for j, lines in enumerate(cells):
                widths[j] = max(widths[j], *(visible_len(ln) for ln in lines))

        def rule(left, mid, right):
            return left + mid.join("─" * (w + 2) for w in widths) + right

        out = [rule("┌", "┬", "┐")]
        for n, (cells, aligns, is_header) in enumerate(rows):
            height = max(len(lines) for lines in cells)
            for k in range(height):
                parts = []
                for j in range(ncols):
                    lines = cells[j] if j < len(cells) else [""]
                    line = lines[k] if k < len(lines) else ""
                    align = aligns[j] if j < len(aligns) else "left"
                    parts.append(" " + align_text(line, widths[j], align) + " ")
                out.append("│" + "│".join(parts) + "│")
            if is_header and n + 1 < len(rows) and not rows[n + 1][2]:
                out.append(rule("├", "┼", "┤"))
        out.append(rule("└", "┴", "┘"))

        captions = [c for c in self.children if isinstance(c, caption)]
        if captions:
            label = str(captions[0]).strip()
            total = sum(widths) + 3 * ncols + 1
            out.insert(0, " " * max((total - visible_len(label)) // 2, 0) + label)
        return "\n".join(out)


class form(div):
    """A <form> is a block box like a <div>: width, height, background, align-items and
    justify-content all work on it (see div)."""
    tag = "form"
    margin = 1

    def __str__(self):
        out = super().__str__()
        return out + "\n" * self.margin if out else out

    @property
    def elements(self):
        return [el for el in self.walk() if isinstance(el, (input_, select, textarea, button))]

    def requestSubmit(self, submitter=None):
        """Like the browser's: validate, fire `submit`, and submit unless a listener calls preventDefault().
        Inside a running session that is what pressing Submit does; outside one only the event fires."""
        action = _SESSION.get("submit")
        if action is not None:
            return action(submitter)
        return self.dispatchEvent(SubmitEvent(submitter=submitter))

    def checkValidity(self):
        """True if every field passes its required / pattern / min / max / ... checks."""
        groups = {}
        for el in self._controls():
            if isinstance(el, textarea) or (isinstance(el, input_) and el.kind not in ("checkbox", "radio")):
                if el.problem(el.value):
                    return False
            elif isinstance(el, input_) and el.kind == "checkbox":
                if el.has_attr("required") and not el.checked:
                    return False
            elif isinstance(el, input_) and el.kind == "radio":
                groups.setdefault(el.attributes.get("name") or id(el), []).append(el)
        return not any(any(r.has_attr("required") for r in g) and not any(r.checked for r in g)
                       for g in groups.values())

    # -- finding things -------------------------------------------------
    def _controls(self):
        found = []
        for el in self.walk():
            if _is_hidden(el):
                continue                                # display: none
            if isinstance(el, (select, textarea)):
                found.append(el)
            elif isinstance(el, input_) and el.kind not in ("hidden",) + BUTTON_KINDS:
                found.append(el)
        return found

    def _buttons(self):
        return [
            el for el in self.walk()
            if (isinstance(el, button) or (isinstance(el, input_) and el.kind in BUTTON_KINDS))
            and not _is_hidden(el)
        ]

    def label_for(self, el):
        """The <label for=id> pointing at `el`, else a <label> wrapped around it."""
        fid = el.attributes.get("id")
        if fid:
            for node in self.walk():
                if isinstance(node, label) and node.attributes.get("for") == fid:
                    return node
        node = el.parent
        while node is not None and node is not self:
            if isinstance(node, label):
                return node
            node = node.parent
        return None

    def caption_of(self, el) -> str:
        lab = self.label_for(el)
        text = lab.caption().rstrip(":").strip() if lab else ""
        if text:
            return text
        if el.attributes.get("placeholder"):
            return _squash(el.attributes["placeholder"])
        name = el.attributes.get("name") or el.attributes.get("id")
        return _humanize(name) if name else "Field"

    def _group_of(self, el) -> str:
        node = el.parent
        while node is not None and node is not self:
            if isinstance(node, fieldset):
                return node.legend_text()
            node = node.parent
        return ""

    # -- values ---------------------------------------------------------
    def reset(self):
        for el in self.walk():
            if isinstance(el, (input_, select, textarea)):
                el.reset()

    def data(self, submitter=None) -> dict:
        """Name -> value, like a browser would submit. Repeated names become lists."""
        out = {}

        def put(name, value):
            if name not in out:
                out[name] = value
            elif isinstance(out[name], list):
                out[name].append(value)
            else:
                out[name] = [out[name], value]

        for el in self.walk():
            if not isinstance(el, (input_, select, textarea)) or _is_disabled(el):
                continue
            name = el.attributes.get("name") or el.attributes.get("id")
            if not name:
                continue
            if isinstance(el, (select, textarea)):
                put(name, el.value)
            elif el.kind in ("checkbox", "radio"):
                if el.checked:
                    put(name, str(el.attributes.get("value") or "on"))
            elif el.kind not in BUTTON_KINDS:
                put(name, el.value)

        if submitter is not None and submitter.attributes.get("name"):
            put(submitter.attributes["name"], str(submitter.attributes.get("value") or ""))
        return out

    # -- interaction ----------------------------------------------------
    def _steps(self):
        controls = [c for c in self._controls() if not (_is_disabled(c) or c.has_attr("readonly"))]
        steps, seen = [], set()
        for c in controls:
            lab = self.label_for(c)
            styles = lab.styles if lab else {}
            caption = self.caption_of(c)
            group = self._group_of(c)

            if isinstance(c, select):
                names = [o.caption() for o in c.options()]
                if names:
                    steps.append(_ChoiceStep(
                        caption, c, names,
                        lambda c=c: c.index,
                        lambda i, c=c: None if i is None else setattr(c, "index", i),
                        False, styles, group))
            elif isinstance(c, textarea) or c.kind not in ("radio", "checkbox"):
                steps.append(_TextStep(c, caption, styles, group))
            elif c.kind == "checkbox":
                steps.append(_CheckStep(c, caption, styles, group))
            else:                                      # radio: one step per name
                key = c.attributes.get("name") or id(c)
                if key in seen:
                    continue
                seen.add(key)
                members = [r for r in controls if isinstance(r, input_) and r.kind == "radio"
                           and (r.attributes.get("name") or id(r)) == key]
                names = []
                for n, r in enumerate(members, 1):
                    r_lab = self.label_for(r)
                    names.append((r_lab.caption() if r_lab else "") or str(r.attributes.get("value") or f"Option {n}"))
                heading = _humanize(c.attributes["name"]) if c.attributes.get("name") else caption
                steps.append(_ChoiceStep(
                    heading, c, names,
                    lambda members=members: next((i for i, r in enumerate(members) if r.checked), None),
                    lambda i, members=members: [setattr(r, "checked", j == i) for j, r in enumerate(members)],
                    any(r.has_attr("required") for r in members), styles, group))
        return steps

    def _images(self):
        """Every visible <img> on the page this form belongs to."""
        doc = self
        while doc.parent is not None:
            doc = doc.parent
        return [i for i in doc.walk() if isinstance(i, img) and not _is_hidden(i) and not _is_disabled(i)]

    def fill(self, review=True, mode="inline"):
        """Ask for every field with prompt_toolkit.

        mode="inline"   edit on the page itself, like a browser: the page fills the
                        screen and scrolls (wheel / PageUp / PageDown) if it is taller;
                        Tab / Shift+Tab or Enter move between the real fields, Space
                        toggles, arrows change a radio/select. A field marked
                        `required` (or invalid) blocks submitting.
        mode="tabs"     the page stays put and the fields are listed in a panel
                        below it; Tab / Shift+Tab move between them
        mode="prompts"  one prompt at a time, then a review step (`review`)

        Returns the submitted data (see data()), or None if the user cancelled
        with Ctrl-C, in which case every field goes back to how it was. When
        prompting is off or there's no terminal it just returns the defaults.
        """
        if mode not in ("inline", "tabs", "prompts"):
            raise ValueError("mode must be 'inline', 'tabs' or 'prompts'")
        if not (_INTERACTIVE and _is_tty()):
            return self.data()
        if not _HAS_PT:
            raise ImportError("Interactive forms need prompt_toolkit:  pip install prompt_toolkit")

        steps = self._steps()
        submits = [b for b in self._buttons() if b.kind == "submit" and not _is_disabled(b)]
        if not steps and not (mode == "inline" and self._images()):
            return self.data(submits[0] if submits else None)

        saved = [(el, el.get_state()) for el in self._controls()]
        try:
            if mode == "inline":
                submitter = self._run_inline(steps)
                while submitter is _REFRESH:               # a listener changed the page: draw it again
                    submitter = self._run_inline(self._steps())
            elif mode == "tabs":
                submitter = self._run_tabs(steps)
            else:
                submitter = self._run_prompts(steps, submits, review)
        except (KeyboardInterrupt, EOFError):
            for el, state in saved:
                el.set_state(state)
            return None
        return self.data(submitter)

    # ---- inline mode: edit on the rendered page ------------------------
    def _render_page(self):
        """Render the whole page and find where every live field of this form landed.

        Returns (lines, spots): `lines` has no escape-sequence markers or hyperlinks left in it,
        `spots` maps id(element) -> (row, column).
        """
        root = self
        while root.parent is not None:
            root = root.parent
        _MARKING["form"] = self
        try:
            raw = str(root).rstrip("\n")
        finally:
            _MARKING["form"] = None
        lines, spots = [], {}
        for row, line in enumerate(raw.split("\n")):
            for m in FIELD_MARK_RE.finditer(line):
                spots[int(m.group(1))] = (row, _display_width(visible(line[:m.start()])))
            lines.append(OSC_RE.sub("", line))
        return lines, spots

    def _run_inline(self, steps):
        lines, spots = self._render_page()
        controls = [c for c in self._controls()
                    if not (_is_disabled(c) or c.has_attr("readonly"))
                    and not (isinstance(c, select) and not c.options())]
        buttons = [b for b in self._buttons() if not _is_disabled(b)]

        cols, rows = shutil.get_terminal_size(fallback=(80, 24))
        fits = rows >= 5 and all(_display_width(visible(ln)) <= cols for ln in lines)
        if not fits or any(id(el) not in spots for el in controls + buttons):
            return self._run_tabs(steps) if steps else None    # can't overlay the page: use the panel layout
        images = [i for i in self._images() if id(i) in spots]

        state = {"msg": "", "scroll": 0, "synced": None, "refreshing": False, "quiet": False}
        committed, actions = {}, {}                # text as of the last `change` event; what clicking each element does
        shot = {"el": None, "text": ""}            # the image being shown full screen, and its screen text
        submitter = [None]
        specs, floats, texts, focus_of, groups = [], [], [], {}, {}
        stops, extent = [], {}                     # tab order: (element, window, is_button); window -> (top, height)
        for c in controls:
            if isinstance(c, input_) and c.kind == "radio":
                groups.setdefault(c.attributes.get("name") or id(c), []).append(c)
        first_submit = next((b for b in buttons if b.kind == "submit"), None)

        # -- scrolling: the page is taller than the screen? show a window onto it ----------
        def rows_now():
            try:
                return get_app().output.get_size().rows
            except Exception:
                return shutil.get_terminal_size(fallback=(80, 24))[1]

        def has_bars():                            # taller than the screen: show the scroll bars
            return len(lines) > rows_now() - 2

        def top_rows():                            # rows above the page (the "more above" bar)
            return 1 if has_bars() else 0

        def viewport():                            # rows left for the page: status + hint, and the two bars
            return max(rows_now() - (4 if has_bars() else 2), 1)

        def clamp(value):
            return min(max(value, 0), max(len(lines) - viewport(), 0))

        def sync_floats():
            """Keep exactly the editors that are fully on screen; the rest show as plain text."""
            state["scroll"] = clamp(state["scroll"])
            key = (state["scroll"], viewport(), top_rows())
            if key == state["synced"]:
                return
            state["synced"] = key
            shown = []
            for top, left, width, height, content, flag in specs:
                y = top - state["scroll"]
                flag[0] = on = y >= 0 and y + height <= key[1]
                # Every editor stays in the layout and is only hidden when it's off screen. Dropping the
                # focused one made prompt_toolkit think the layout had lost its focus, and it then ignored the
                # mouse everywhere (wheel, bars, clicks) until you moved focus to a visible field.
                shown.append(Float(content=content, left=left if on else 0,
                                   top=y + key[2] if on else 0, width=width, height=height))
            floats[:] = shown + [overlay_float]
            try:
                get_app().layout.update_parents_relations()
            except Exception:
                pass

        def scroll_by(delta):
            state["scroll"] = clamp(state["scroll"] + delta)
            get_app().invalidate()

        def reveal(win):
            top, height = extent[id(win)]
            first, view = state["scroll"], viewport()
            if top < state["scroll"]:
                first = top - 1                    # keep the line above (usually its label) in view
            elif top + height > state["scroll"] + view:
                first = top + height - view + 1
            state["scroll"] = clamp(first)

        def goto(win):
            leave_current()                        # a field that was edited fires `change` as focus leaves it
            reveal(win)
            sync_floats()
            get_app().layout.focus(win)
            page_root._active = next((e for e, w, _ in stops if w is win), None)
            get_app().invalidate()

        # -- moving between fields -------------------------------------------
        def focusable(win):
            try:
                return bool(win.content.is_focusable())
            except AttributeError:
                return True

        def stop_index(win):
            return next((i for i, (_, w, _) in enumerate(stops) if w is win), -1)

        def tab(step):
            n = len(stops)
            i = stop_index(get_app().layout.current_window)
            i = i if i >= 0 else (-1 if step > 0 else 0)
            for k in range(1, n + 1):
                j = (i + step * k) % n
                if focusable(stops[j][1]):
                    return goto(stops[j][1])

        def advance(win):
            """Enter: go to the next field (the Submit button comes after the last one)."""
            i, n = stop_index(win), len(stops)
            if first_submit is None:               # nothing to press: Enter on the last field submits
                nxt = next((j for j in range(i + 1, n) if focusable(stops[j][1]) and not stops[j][2]), None)
                return goto(stops[nxt][1]) if nxt is not None else submit()
            nxt = next((j for j in range(i + 1, n) if focusable(stops[j][1])), None)
            return goto(stops[nxt][1]) if nxt is not None else tab(1)

        # -- actions ------------------------------------------------------
        def first_problem():
            typed = {id(el): ta for el, ta in texts}
            done = set()
            for c in controls:
                if isinstance(c, select):
                    continue
                if isinstance(c, textarea) or c.kind not in ("radio", "checkbox"):
                    msg = c.problem(typed[id(c)].text)
                elif c.kind == "checkbox":
                    msg = "this box must be ticked" if c.has_attr("required") and not c.checked else None
                else:
                    key = c.attributes.get("name") or id(c)
                    if key in done:
                        continue
                    done.add(key)
                    group = groups[key]
                    needed = any(r.has_attr("required") for r in group) and not any(r.checked for r in group)
                    msg = "choose one of the options" if needed else None
                if msg:
                    return c, f"{self.caption_of(c)}: {msg}"
            return None

        # -- DOM events: listeners run as things happen, and the page redraws if they changed it ----
        def sync_texts():
            """A listener may have set el.value: show it in the editor."""
            state["quiet"] = True
            try:
                for el, ta in texts:
                    if ta.text != el.value:
                        ta.text = el.value
            finally:
                state["quiet"] = False

        def refresh():
            """A listener changed the page itself: leave this screen so it is drawn again from the new DOM."""
            if state["refreshing"]:
                return
            state["refreshing"] = True
            for el, ta in texts:
                el.value = ta.text
            current = get_app().layout.current_window
            self._resume = {"focus": next((e for e, w, _ in stops if w is current), None), "scroll": state["scroll"]}
            get_app().exit(result=_REFRESH)

        def fire(target, event):
            before = _DOM_VERSION[0]
            allowed = target.dispatchEvent(event)
            sync_texts()
            if _DOM_VERSION[0] != before:
                refresh()
            return allowed

        def leave_current():
            current = get_app().layout.current_window
            for el, ta in texts:
                if focus_of.get(id(el)) is current and el.value != committed.get(id(el), el.value):
                    committed[id(el)] = el.value
                    fire(el, Event("change", bubbles=True))

        def submit(btn=None):
            leave_current()
            problem = first_problem()
            if problem:                            # like a browser: refuse, and point at the field
                el, state["msg"] = problem
                goto(focus_of[id(el)])
                return False
            for el, ta in texts:
                el.value = ta.text
            chosen = btn or first_submit
            if not fire(self, SubmitEvent(submitter=chosen)):       # a listener called preventDefault(): stay
                state["msg"] = ""
                get_app().invalidate()
                return False
            if state["refreshing"]:
                return False
            submitter[0] = chosen
            get_app().exit(result=True)
            return True

        def reset():
            if not fire(self, Event("reset", bubbles=True, cancelable=True)) or state["refreshing"]:
                return
            self.reset()
            sync_texts()
            state["msg"] = ""
            get_app().invalidate()

        def press(btn):
            if not fire(btn, MouseEvent("click")) or state["refreshing"]:
                return
            if btn.kind == "submit" and not getattr(self, "_page_mode", False):
                submit(btn)
            elif btn.kind == "reset":
                reset()

        def place(el, content, dx, dy, width, height, target, is_button=False):
            row, col = spots[id(el)]
            flag = [False]                                   # on screen right now?
            content = ConditionalContainer(content, filter=Condition(lambda flag=flag: flag[0]))
            specs.append((row + dy, col + dx, width, height, content, flag))
            extent[id(target)] = (row + dy, height)
            focus_of[id(el)] = target
            stops.append((el, target, is_button))

        def cell(text, keys, width, act, focusable=True, css=""):
            """A focusable one-line control that redraws itself (reverse video while focused)."""
            holder = []

            def click(event):
                if event.event_type == MouseEventType.MOUSE_UP:
                    try:
                        get_app().layout.focus(holder[0])      # a click moves focus here first
                    except ValueError:
                        pass
                    act()

            def fragments():
                focused = get_app().layout.current_window is holder[0]
                return [((css + " reverse").strip() if focused else css, text(), click)]

            win = Window(
                FormattedTextControl(fragments, focusable=focusable, key_bindings=keys, show_cursor=False),
                width=width, height=1)
            holder.append(win)
            return win

        def static_width(el):
            return _display_width(visible(el._render()))

        # -- one overlay per field, in document order (= Tab order) --------
        live = {id(x) for x in controls + buttons + images}
        page_root = self
        while page_root.parent is not None:
            page_root = page_root.parent
        for el in page_root.walk():                  # the whole page: images can sit outside the form
            if id(el) not in live:
                continue
            keys = KeyBindings()
            keys.add("enter")(lambda e, el=el: advance(focus_of[id(el)]))

            if isinstance(el, button) or (isinstance(el, input_) and el.kind in BUTTON_KINDS):
                act = lambda b=el: press(b)
                actions[id(el)] = act
                keys.add(" ")(lambda e, act=act: act())
                keys.add("enter")(lambda e, act=act: act())          # on a button, Enter presses it
                win = cell(lambda el=el: visible(el._render()), keys, static_width(el), act, css=_pt_style(el.styles))
                place(el, win, 0, 0, static_width(el), 1, win, True)

            elif isinstance(el, img):                        # Enter / Space / click shows the picture
                show = lambda el=el: click_image(el)
                actions[id(el)] = show
                keys.add(" ")(lambda e, show=show: show())
                keys.add("enter")(lambda e, show=show: show())
                win = cell(lambda el=el: visible(el._render()), keys, static_width(el), show,
                           css=_pt_style(el.styles))
                place(el, win, 0, 0, static_width(el), 1, win, True)

            elif isinstance(el, select):
                options = el.options()

                def move(step, el=el, n=len(options)):
                    el.index = (el.index + step) % n
                    fire(el, Event("input", bubbles=True))
                    fire(el, Event("change", bubbles=True))
                for name, step in (("down", 1), ("right", 1), (" ", 1), ("up", -1), ("left", -1)):
                    keys.add(name)(lambda e, step=step, move=move: move(step))
                win = cell(lambda el=el: visible(el._render()), keys, static_width(el), lambda move=move: move(1),
                           css=_pt_style(el.styles))
                place(el, win, 0, 0, static_width(el), 1, win)

            elif isinstance(el, input_) and el.kind == "checkbox":
                def toggle(el=el):
                    el.checked = not el.checked
                    if not fire(el, MouseEvent("click")):          # preventDefault(): undo it, like a browser
                        el.checked = not el.checked
                        return
                    fire(el, Event("input", bubbles=True))
                    fire(el, Event("change", bubbles=True))
                actions[id(el)] = toggle
                keys.add(" ")(lambda e, toggle=toggle: toggle())
                win = cell(lambda el=el: "[x]" if el.checked else "[ ]", keys, 3, toggle, css=_pt_style(el.styles))
                place(el, win, 0, 0, 3, 1, win)

            elif isinstance(el, input_) and el.kind == "radio":
                group = groups[el.attributes.get("name") or id(el)]

                def pick(target, group=group):
                    before = [r.checked for r in group]
                    for r in group:
                        r.checked = r is target
                    goto(focus_of[id(target)])
                    if not fire(target, MouseEvent("click")):      # preventDefault(): put it back
                        for r, was in zip(group, before):
                            r.checked = was
                        return
                    if not before[group.index(target)]:            # it became checked: input + change
                        fire(target, Event("input", bubbles=True))
                        fire(target, Event("change", bubbles=True))
                actions[id(el)] = lambda el=el, pick=pick: pick(el)

                def shift(step, el=el, group=group, pick=pick):
                    pick(group[(group.index(el) + step) % len(group)])

                def tab_stop(el=el, group=group):          # one Tab stop per group, like a browser
                    checked = next((r for r in group if r.checked), None)
                    return el is checked or (checked is None and el is group[0])

                keys.add(" ")(lambda e, el=el, pick=pick: pick(el))
                for name, step in (("down", 1), ("right", 1), ("up", -1), ("left", -1)):
                    keys.add(name)(lambda e, step=step, shift=shift: shift(step))
                win = cell(lambda el=el: "(•)" if el.checked else "( )", keys, 3,
                           lambda el=el, pick=pick: pick(el), focusable=Condition(tab_stop),
                           css=_pt_style(el.styles))
                place(el, win, 0, 0, 3, 1, win)

            else:                                              # text-like input or <textarea>
                multiline = isinstance(el, textarea)
                holder, processors = [], []
                placeholder = str(el.attributes.get("placeholder") or "")
                if placeholder:
                    processors.append(ConditionalProcessor(
                        AfterInput(placeholder, style="class:placeholder"),
                        Condition(lambda holder=holder: not holder[0].text)))
                if multiline:                                  # Enter inserts a newline here; Tab leaves
                    box_w, box_h = el._box
                    ta = TextArea(text=el.value, multiline=True, wrap_lines=True, width=box_w, height=box_h,
                                  input_processors=processors or None,
                                  style=("class:field " + _pt_style(el.styles)).strip())
                    content, dx, dy, w, h = ta, 1, 1, box_w, box_h     # inside the drawn border
                else:
                    width = static_width(el)
                    ta = TextArea(text=el.value, multiline=False, wrap_lines=False,
                                  password=el.kind == "password", width=max(width - 2, 1), height=1,
                                  accept_handler=lambda buf, el=el: (advance(focus_of[id(el)]), True)[1],
                                  input_processors=processors or None,
                                  style=("class:field " + _pt_style(el.styles)).strip())
                    bracket = lambda ch, css=_pt_style(el.styles): Window(
                        FormattedTextControl(ch), width=1, height=1, style=css)
                    content, dx, dy, w, h = VSplit([bracket("["), ta, bracket("]")]), 0, 0, width, 1
                holder.append(ta)
                texts.append((el, ta))
                committed[id(el)] = el.value

                def typed(buffer, el=el, ta=ta):               # keep el.value live and fire `input` while typing
                    el.value = ta.text
                    if not state["quiet"]:
                        fire(el, Event("input", bubbles=True))
                ta.buffer.on_text_changed += typed
                place(el, content, dx, dy, w, h, getattr(ta, "window", ta))

        # -- the screen ---------------------------------------------------
        def wheel(mouse_event):
            """Mouse wheel over the page. Returns True if it was a wheel event."""
            if os.environ.get("TUI_DEBUG_MOUSE"):          # diagnostics: show what the terminal sends
                state["msg"] = f"mouse event: {mouse_event.event_type}"
                get_app().invalidate()
            if mouse_event.event_type == MouseEventType.SCROLL_DOWN:
                scroll_by(3)
                return True
            if mouse_event.event_type == MouseEventType.SCROLL_UP:
                scroll_by(-3)
                return True
            return False

        class PageControl(FormattedTextControl):
            def mouse_handler(self, mouse_event):
                return None if wheel(mouse_event) else super().mouse_handler(mouse_event)

        class PageWindow(Window):
            def _mouse_handler(self, mouse_event):         # fallback for wheel events the control never sees
                return None if wheel(mouse_event) else super()._mouse_handler(mouse_event)

        def columns_now():
            try:
                return get_app().output.get_size().columns
            except Exception:
                return shutil.get_terminal_size(fallback=(80, 24))[0]

        def page_text():
            """The visible slice of the page. Every cell is filled in (with spaces), because the wheel
            only reaches the page where something was drawn: blank lines used to swallow it."""
            sync_floats()
            view = lines[state["scroll"]: state["scroll"] + viewport()]
            view += [""] * (viewport() - len(view))
            width = columns_now()
            return ANSI("\n".join(ln + " " * max(width - visible_len(ln), 0) for ln in view))

        def hint_text():
            text = "Tab / Shift+Tab: move   Enter: next field / open image   Space: toggle   Arrows: change option   Ctrl+C: cancel"
            span = len(lines) - viewport()
            if span > 0:
                text += f"   Wheel / PgUp / PgDn / click the bars: scroll ({round(100 * state['scroll'] / span)}%)"
            return [("class:hint", text)]

        def bar_text(above):
            """A dummy line outside the content: says how much is hidden, and scrolls when clicked."""
            hidden_above = state["scroll"]
            hidden_below = max(len(lines) - viewport() - state["scroll"], 0)
            step = max(viewport() - 1, 1)
            if above:
                label = f"▲ {hidden_above} more lines above - click here or press PgUp" if hidden_above else "- top of page -"
                delta = -step
            else:
                label = f"▼ {hidden_below} more lines below - click here or press PgDn" if hidden_below else "- end of page -"
                delta = step

            def click(event):
                if event.event_type == MouseEventType.MOUSE_UP:
                    scroll_by(delta)
            return [("class:bar", label.center(columns_now()), click)]

        def bar(above):
            return PageWindow(PageControl(lambda: bar_text(above)), height=lambda: 1 if has_bars() else 0, wrap_lines=False)

        # -- the picture viewer: a full-screen layer that any key closes ------------------
        def open_image(el):
            shot["el"] = el
            shot["text"] = _image_screen(el, columns_now(), rows_now())
            get_app().layout.focus(viewer_window)
            get_app().invalidate()

        def close_image():
            el, shot["el"] = shot["el"], None
            if el is not None:
                goto(focus_of[id(el)])                 # back to the image's button

        def any_key(event):
            if event.key_sequence and event.key_sequence[0].key in _non_keys():
                return                                  # mouse movement / terminal replies aren't key presses
            close_image()

        view_keys = KeyBindings()
        view_keys.add(Keys.Any)(any_key)
        viewer_window = Window(
            FormattedTextControl(lambda: ANSI(shot["text"]), focusable=True, key_bindings=view_keys,
                                 show_cursor=False),
            wrap_lines=False, style="bg:#000000")
        overlay_float = Float(
            content=ConditionalContainer(viewer_window, filter=Condition(lambda: shot["el"] is not None)),
            top=0, left=0, right=0, bottom=0)

        def click_image(el):
            if fire(el, MouseEvent("click")) and not state["refreshing"]:
                open_image(el)

        def click_el(el):
            """el.click() called from a listener or a script while the session is running."""
            act = actions.get(id(el))
            return act() if act is not None else fire(el, MouseEvent("click"))

        def focus_el(el):
            win = focus_of.get(id(el))
            if win is not None:
                goto(win)

        page = PageWindow(PageControl(page_text), wrap_lines=False)
        status = Window(FormattedTextControl(lambda: [("class:error", state["msg"])]), height=1)
        hint = Window(FormattedTextControl(hint_text), height=1)
        root = FloatContainer(content=HSplit([bar(True), page, bar(False), status, hint]), floats=floats)

        def unless_viewing(action):
            """While a picture is open, every key (these included) only closes it."""
            return lambda e: close_image() if shot["el"] is not None else action(e)

        keys = KeyBindings()
        keys.add("tab")(unless_viewing(lambda e: tab(1)))
        keys.add("s-tab")(unless_viewing(lambda e: tab(-1)))
        keys.add("pagedown")(unless_viewing(lambda e: scroll_by(max(viewport() - 1, 1))))
        keys.add("pageup")(unless_viewing(lambda e: scroll_by(-max(viewport() - 1, 1))))
        keys.add(Keys.ScrollDown)(lambda e: scroll_by(3))        # wheel events that arrive without a position
        keys.add(Keys.ScrollUp)(lambda e: scroll_by(-3))

        @keys.add("c-c", eager=True)
        def _cancel(event):
            if shot["el"] is not None:
                close_image()
            else:
                event.app.exit(exception=KeyboardInterrupt)

        resume, self._resume = getattr(self, "_resume", None), None
        first = stops[0][1]
        if resume:                                     # the page was redrawn after a listener changed it
            state["scroll"] = clamp(resume["scroll"])
            if resume["focus"] is not None and id(resume["focus"]) in focus_of:
                first = focus_of[id(resume["focus"])]
        reveal(first)                                  # the first field may be below the fold
        sync_floats()
        page_root._active = next((e for e, w, _ in stops if w is first), None)
        _SESSION.clear()
        _SESSION.update(submit=submit, click=click_el, focus=focus_el)
        js_engine = getattr(page_root, "_js", None)

        def js_tick(_app=None):
            """setTimeout / setInterval callbacks, and anything they change on the page."""
            if js_engine is None or state["refreshing"]:
                return
            before = _DOM_VERSION[0]
            changed = js_engine.pump()
            sync_texts()
            if changed or _DOM_VERSION[0] != before:
                refresh()
        try:
            app = Application(
            layout=Layout(root, focused_element=first),
            key_bindings=merge_key_bindings([load_key_bindings(), keys]),
            style=Style.from_dict({
                "field": "bg:#303030 #f0f0f0",
                "placeholder": "#808080",
                "focus": "reverse",
                "error": "#ff5f5f bold",
                "hint": "#808080",
                "bar": "bg:#2a2a2a #9aa0a6",
            }),
            mouse_support=True,
            full_screen=True,
            refresh_interval=0.05 if js_engine is not None else None,
        )
            if js_engine is not None:
                app.before_render += js_tick
            result = app.run()
        finally:
            _SESSION.clear()
        return _REFRESH if result is _REFRESH else submitter[0]

    # ---- tab mode ------------------------------------------------------
    def _layout_rows(self, node, by_anchor, label_w):
        """Layout rows for `node`'s descendants, in document order; fieldsets become frames."""
        rows = []
        for child in node.children:
            if not isinstance(child, Element):
                continue
            step = by_anchor.get(id(child))
            if step is not None:
                rows.append(step.row(label_w))
            elif isinstance(child, fieldset):
                inner = self._layout_rows(child, by_anchor, label_w)
                if inner:
                    rows.append(Frame(HSplit(inner), title=child.legend_text()))
            else:
                rows.extend(self._layout_rows(child, by_anchor, label_w))
        return rows

    def _run_tabs(self, steps):
        state, submitter = {"msg": ""}, [None]
        for step in steps:
            step.make_widget()
            step.load()
        label_w = max(step.label_width() for step in steps)

        def submit(btn):
            app = get_app()
            for step in steps:
                problem = step.check()
                if problem:
                    state["msg"] = f"{step.caption}: {problem}"
                    app.layout.focus(step.widget)
                    app.invalidate()
                    return
            for step in steps:
                step.store()
            submitter[0] = btn
            app.exit(result=True)

        def reset():
            self.reset()
            for step in steps:
                step.load()
            state["msg"] = ""
            get_app().invalidate()

        buttons = []
        live = [b for b in self._buttons() if not _is_disabled(b) and b.kind != "button"]
        if not any(b.kind == "submit" for b in live):
            live.insert(0, None)                       # no submit button in the HTML: add one
        for b in live:
            if b is None:
                text, handler = "Submit", (lambda: submit(None))
            elif b.kind == "submit":
                text, handler = b.caption(), (lambda b=b: submit(b))
            else:
                text, handler = b.caption(), reset
            buttons.append(Button(text, handler=handler, width=max(_display_width(text) + 4, 10)))

        body = self._layout_rows(self, {id(s.anchor): s for s in steps}, label_w)
        root = HSplit([
            *body,
            Window(height=1),
            VSplit([Window(width=label_w, height=1), *buttons], padding=2),
            Window(FormattedTextControl(lambda: [("class:error", state["msg"])]), height=1),
            Window(FormattedTextControl([("class:hint", "Tab / Shift+Tab: move   Enter: next   Space: select   Ctrl+C: cancel")]), height=1),
        ])

        keys = KeyBindings()
        keys.add("tab")(focus_next)
        keys.add("s-tab")(focus_previous)

        @keys.add("c-c", eager=True)
        def _cancel(event):
            event.app.exit(exception=KeyboardInterrupt)

        Application(
            layout=Layout(root, focused_element=steps[0].widget),
            key_bindings=merge_key_bindings([load_key_bindings(), keys]),
            style=Style.from_dict({
                "field": "bg:#303030 #f0f0f0",
                "placeholder": "#808080",
                "error": "#ff5f5f bold",
                "hint": "#808080",
            }),
            mouse_support=True,
            full_screen=False,
            erase_when_done=True,
        ).run()
        return submitter[0]

    # ---- prompt mode ---------------------------------------------------
    def _run_prompts(self, steps, submits, review):
        steps = list(steps)
        chosen = [0]
        if len(submits) > 1:                           # several submit buttons: ask which was "pressed"
            steps.append(_ChoiceStep(
                "Action", None, [b.caption() for b in submits],
                lambda: chosen[0], lambda i: chosen.__setitem__(0, i), True))
        session = PromptSession(history=DummyHistory())   # no up-arrow recall of earlier answers

        def ask_all():
            group = ""
            for step in steps:
                if step.group != group and step.group:
                    print_formatted_text(ANSI("\n" + apply_styles(f"── {visible(step.group)} ──", {"font-weight": "bold"})))
                group = step.group
                step.ask(session)

        while True:
            ask_all()
            restart = False
            while review and len(steps) > 1:
                _print_review(steps)
                answer = session.prompt(
                    ANSI("Enter to submit · number to edit · r to reset · c to cancel: "),
                    validator=_FieldValidator(lambda t: _review_problem(t, len(steps))),
                    validate_while_typing=False,
                ).strip().lower()
                if answer in ("", "y", "yes"):
                    break
                if answer in ("c", "cancel"):
                    raise KeyboardInterrupt
                if answer in ("r", "reset"):
                    self.reset()
                    chosen[0] = 0
                    restart = True
                    break
                steps[int(answer) - 1].ask(session)
            if not restart:
                break
        return submits[chosen[0]] if submits else None



HTML_TAGS = {
    "html": HTML, "head": head, "title": title, "style": style, "script": script, "body": body,
    "section": section, "article": article, "header": header, "footer": footer,
    "nav": nav, "main": main, "aside": aside, "div": div, "p": p,
    "h1": h1, "h2": h2, "h3": h3, "h4": h4, "h5": h5, "h6": h6,
    "blockquote": blockquote, "pre": pre, "span": span, "strong": strong, "b": b,
    "em": em, "i": i, "cite": cite, "u": u, "ins": ins, "s": s,
    "del": del_, "small": small, "mark": mark, "code": code, "kbd": kbd,
    "sub": sub, "sup": sup, "q": q, "a": a, "br": br, "hr": hr,
    "img": img, "video": video, "audio": audio, "ul": ul, "ol": ol, "li": li, "dl": dl, "dt": dt,
    "dd": dd, "table": table, "caption": caption, "tr": tr,
    "thead": thead, "tbody": tbody, "tfoot": tfoot, "th": th, "td": td,
    "form": form, "input": input_, "button": button, "label": label, "select": select, "option": option,
    "textarea": textarea, "fieldset": fieldset, "legend": legend, "link": link, "meta": meta,
}
VOID_TAGS = {"br", "hr", "img", "input", "meta", "link", "area", "base", "col", "embed", "param", "source", "track", "wbr"}


class _HTMLNode:
    def __init__(self, tag=None, attrs=None, text=None):
        self.tag = tag
        self.attrs = attrs or {}
        self.text = text
        self.children = []


class _HTMLTreeParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = _HTMLNode("root")
        self.stack = [self.root]
        self.raw_text_tag = None

    def handle_starttag(self, tag, attrs):
        if self.raw_text_tag:
            self.stack[-1].children.append(_HTMLNode(text=f"<{tag}>"))
            return
        node = _HTMLNode(tag, dict(attrs))
        self.stack[-1].children.append(node)
        if tag in ("script", "style", "textarea"):
            self.raw_text_tag = tag
        if tag not in VOID_TAGS:
            self.stack.append(node)

    def handle_startendtag(self, tag, attrs):
        if self.raw_text_tag:
            self.stack[-1].children.append(_HTMLNode(text=f"<{tag} />"))
            return
        self.stack[-1].children.append(_HTMLNode(tag, dict(attrs)))

    def handle_endtag(self, tag):
        if self.raw_text_tag:
            if tag == self.raw_text_tag:
                self.raw_text_tag = None
                for index in range(len(self.stack) - 1, 0, -1):
                    if self.stack[index].tag == tag:
                        del self.stack[index:]
                        break
            else:
                self.stack[-1].children.append(_HTMLNode(text=f"</{tag}>"))
            return
        for index in range(len(self.stack) - 1, 0, -1):
            if self.stack[index].tag == tag:
                del self.stack[index:]
                break

    def handle_data(self, data):
        if data:
            self.stack[-1].children.append(_HTMLNode(text=data))


def _parse_inline_style(value):
    result = {}
    for declaration in _split_list(value or "", ";"):
        if ":" not in declaration:
            continue
        key, val = declaration.split(":", 1)
        key, val = key.strip(), re.sub(r"\s*!important\s*$", "", val.strip(), flags=re.I)
        if not key.startswith("--"):                         # custom property names are case-sensitive
            key = key.lower()
            key = _CSS_ALIASES.get(key, key)
        if key and _valid_declaration(key, val):             # CSS we can't make sense of is skipped
            result[key] = val
    return result


def _node_to_element(node):
    if node.text is not None:
        return Text(node.text)
    cls = HTML_TAGS.get(node.tag)
    children = []
    for child in node.children:
        converted = _node_to_element(child)
        if isinstance(converted, list):
            children.extend(converted)
        elif converted is not None:
            children.append(converted)
    attrs = dict(node.attrs)
    style_attr = _parse_inline_style(attrs.pop("style", ""))
    if style_attr:
        attrs["style"] = style_attr
    # An HTML attribute called parent / children / self (reddit's login page has one) would be taken for the constructor's
    # own argument of that name and crash it, so those are set aside and put back as plain attributes afterwards.
    clashing = {k: attrs.pop(k) for k in ("self", "parent", "children") if k in attrs}
    if cls is None:                      # a tag we don't know: keep it, as an inline container, so it can be found
        element = Generic(children=children, **attrs)
        element.tag = node.tag
    else:
        element = cls(children=children, **attrs)
    if clashing:
        element.attributes.update(clashing)
    return element


def _flatten_nodes(nodes):
    result = []
    outermost = not _STYLE_DEFER[0]
    _STYLE_DEFER[0] += 1                                 # compute styles once for the finished tree, not at every level
    try:
        for node in nodes:
            converted = _node_to_element(node)
            if isinstance(converted, list):
                result.extend(converted)
            elif converted is not None:
                result.append(converted)
    finally:
        _STYLE_DEFER[0] -= 1
    if outermost:
        for el in result:
            el._compute_styles()
    return result


def _prefetch_stylesheets(root):
    """Download a page's <link rel=stylesheet> files side by side before the tree is built (which would fetch them one
    after the other); the browser's download cache then answers each request instantly."""
    if FETCH_HOOK is None or not PAGE_URL:
        return
    todo, stack = [], list(root.children)
    while stack:
        node = stack.pop()
        stack.extend(node.children)
        if node.tag != "link" or "stylesheet" not in str(node.attrs.get("rel") or "").lower().split():
            continue
        href = str(node.attrs.get("href") or "").strip()
        if href and not href.startswith(("data:", "blob:", "javascript:")) and _media_ok(node.attrs.get("media")) and "disabled" not in node.attrs:
            urls = candidate_urls(href)
            if urls and urls[0].startswith(("http://", "https://")):
                todo.append(urls[0])
    if len(todo) < 2:
        return
    from concurrent.futures import ThreadPoolExecutor

    def get(url):
        try:
            fetch_url_bytes(url)
        except Exception:
            pass
    with ThreadPoolExecutor(max_workers=min(8, len(todo))) as pool:
        list(pool.map(get, todo))


def parse_html_to_terminal(html_string: str) -> HTML:
    parser = _HTMLTreeParser()
    parser.feed(html_string)
    parser.close()
    _prefetch_stylesheets(parser.root)
    global document
    _STYLE_DEFER[0] += 1
    try:
        children = _flatten_nodes(parser.root.children)
        if len(children) == 1 and isinstance(children[0], HTML):
            page = children[0]
        else:
            page = HTML(children=children)
    finally:
        _STYLE_DEFER[0] -= 1
    page._compute_styles()              # rules from any <style> or <link>, and :last-child etc., need the whole tree
    document = page                     # the page parsed last is the global `document`, like in a browser
    return page


def _element_to_code(node, indent=0):
    pad = " " * indent
    if isinstance(node, Text):
        return pad + repr(node.text)
    args = []
    if node.attributes:
        args.append("**" + repr(node.attributes))
    if node.children:
        rendered = [_element_to_code(child, indent + 4) for child in node.children]
        args.append("children=[\n" + ",\n".join(rendered) + "\n" + " " * (indent + 4) + "]")
    if not args:
        return pad + f"{type(node).__name__}()"
    return pad + f"{type(node).__name__}(" + ", ".join(args) + ")"


def parse_html_to_code(html_string: str) -> str:
    return _element_to_code(parse_html_to_terminal(html_string))

def js_enable(doc, force=False, **options):
    """Give `doc` a JavaScript engine (jsengine.py) and run its <script>s. Returns the JSDom, or None
    when the page has no scripts / handlers (unless `force`). Options go to jsengine.attach_dom()."""
    if getattr(doc, "_js", None) is not None:
        return doc._js
    if not force:
        has_script = any(el.tag == "script" for el in doc.walk())
        has_handler = any(k.startswith("on") for el in doc.walk() for k in el.attributes)
        if not (has_script or has_handler):
            return None
    import jsengine
    dom = jsengine.attach_dom(doc, sys.modules[__name__], **options)
    doc._js = dom
    dom.start()
    doc._ready = True
    return dom


_storage = None


def get_local_storage():
    """The default store: localStorage._default_path, else .localStorage.json next to the page."""
    global _storage
    if _storage is None:
        path = localStorage._default_path or getattr(localStorage, "_path", None) \
            or os.path.join(IMAGE_BASE_DIR, ".localStorage.json")
        _storage = localStorage(path)
    return _storage


class _SessionStorage(localStorage):
    """sessionStorage: the same API, kept in memory for as long as the program runs."""

    def __init__(self):
        self.path, self._data = "<memory>", {}

    def _load(self):
        pass

    def _save(self):
        pass

    def __repr__(self):
        return f"sessionStorage({len(self._data)} keys)"


sessionStorage = _SessionStorage()
