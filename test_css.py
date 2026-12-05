import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper as h
h.ANSI_OK = True; h.set_viewport(100, 30)
def styles_of(html, sel_id):
    h.STYLES.clear(); h.PAGE_URL = ""
    doc = h.parse_html_to_terminal(html)
    el = doc.getElementById(sel_id)
    return el.styles if el else None
cases = {
 "media max-width:600px (should NOT apply on 100 cols)": ('<style>@media (max-width: 600px){#t{color:red}}</style><p id=t>x</p>', "color", None),
 "media min-width:600px (should apply)": ('<style>@media (min-width: 600px){#t{color:red}}</style><p id=t>x</p>', "color", "red"),
 "media prefers-color-scheme:light (should NOT apply)": ('<style>@media (prefers-color-scheme: light){#t{color:red}}</style><p id=t>x</p>', "color", None),
 "adjacent sibling li + li": ('<style>li + li{color:red}</style><ul><li id=a>1</li><li id=t>2</li></ul>', "color", "red"),
 "general sibling h1 ~ p": ('<style>h1 ~ p{color:red}</style><h1>h</h1><p id=t>x</p>', "color", "red"),
 ":nth-child(2)": ('<style>li:nth-child(2){color:red}</style><ul><li>1</li><li id=t>2</li></ul>', "color", "red"),
 ":nth-child(odd) on 3rd": ('<style>li:nth-child(odd){color:red}</style><ul><li>1</li><li>2</li><li id=t>3</li></ul>', "color", "red"),
 ":nth-of-type(2)": ('<style>p:nth-of-type(2){color:red}</style><div><span>a</span><p>1</p><p id=t>2</p></div>', "color", "red"),
 ":first-of-type": ('<style>p:first-of-type{color:red}</style><div><span>a</span><p id=t>1</p><p>2</p></div>', "color", "red"),
 ":is()": ('<style>:is(h1,p){color:red}</style><p id=t>x</p>', "color", "red"),
 ":where()": ('<style>:where(p){color:red}</style><p id=t>x</p>', "color", "red"),
 ":not(.a,.b)": ('<style>p:not(.a,.b){color:red}</style><p id=t>x</p>', "color", "red"),
 ":has(span)": ('<style>div:has(span){color:red}</style><div id=t><span>a</span></div>', "color", "red"),
 "@supports": ('<style>@supports (display:grid){#t{color:red}}</style><p id=t>x</p>', "color", "red"),
 "@supports not": ('<style>@supports not (display:grid){#t{color:red}}</style><p id=t>x</p>', "color", None),
 "@layer block": ('<style>@layer base{#t{color:red}}</style><p id=t>x</p>', "color", "red"),
 "@container": ('<style>@container (min-width:100px){#t{color:red}}</style><p id=t>x</p>', "color", "red"),
 "attr i flag": ('<style>[type="TEXT" i]{color:red}</style><input id=t type=text>', "color", "red"),
 "CSS nesting": ('<style>div{ & p{color:red} }</style><div><p id=t>x</p></div>', "color", "red"),
 "important beats later": ('<style>#t{color:red !important} p{color:blue}</style><p id=t>x</p>', "color", "red"),
 "inline beats sheet": ('<style>#t{color:red}</style><p id=t style="color:blue">x</p>', "color", "blue"),
 "inheritance of color": ('<style>div{color:red}</style><div><p id=t>x</p></div>', "color", "red"),
 "universal *": ('<style>*{color:red}</style><p id=t>x</p>', "color", "red"),
 "attr ^=": ('<style>a[href^="http"]{color:red}</style><a id=t href="http://x">x</a>', "color", "red"),
 ":lang(en)": ('<style>p:lang(en){color:red}</style><p id=t lang=en>x</p>', "color", "red"),
 ":last-of-type": ('<style>p:last-of-type{color:red}</style><div><p>1</p><p id=t>2</p><span></span></div>', "color", "red"),
 ":nth-last-child(1)": ('<style>li:nth-last-child(1){color:red}</style><ul><li>1</li><li id=t>2</li></ul>', "color", "red"),
}
ok = 0
for name, (html, prop, want) in cases.items():
    try:
        got = (styles_of(html, "t") or {}).get(prop)
    except Exception as e:
        got = f"EXC {type(e).__name__}"
    good = (got == want) or (want is None and got in (None,))
    ok += good
    print(("PASS" if good else "FAIL"), name, "->", got)
print(ok, "/", len(cases)); sys.exit(0 if ok == len(cases) else 1)
