"""Throws hostile and modern CSS (values and selectors) at the renderer; every run must finish without an error.
   Run:  python tests/fuzz_css.py"""
import sys, itertools, traceback
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import helper as h
h.ANSI_OK=True; h.set_viewport(100,30)
props=["color","background","background-color","width","height","min-width","max-width","min-height","margin","margin-left","padding","padding-top","gap","display","text-align","white-space","vertical-align","align-items","align-self","justify-content","text-transform","text-decoration","font-weight","font-style","font-size","line-height","border","flex","flex-basis","grid-template-columns","position","overflow","opacity","visibility","z-index","order","content","transform","--x","--y","unknown-prop","-webkit-foo"]
vals=["","0","12","-3","1.5","50%","-50%","100vw","10vh","3rem","2em","12px","1px","0.5","1e3","calc(100% - 2rem)","calc(","calc()","calc(1/0)","min(1,)","max()","clamp(1,2)","clamp(2rem,5vw,3.5rem)","var(--x)","var(--missing)","var(--x, 10)","var(","var(--x,var(--y,#fff))","auto","inherit","initial","unset","none","fit-content","max-content","normal","red","#fff","#12","#12345","#gggggg","rgb(","rgb(1,2)","rgba(0,0,0,0)","hsl(120,50%,50%)","hsl(abc)","transparent","currentcolor","color-mix(in srgb,red 50%,blue)","light-dark(#fff,#000)","oklch(.7 .1 200)","url(x.png)","url(","linear-gradient(red,blue)","linear-gradient(","radial-gradient(circle,#fff,#000)","conic-gradient(red,blue)","repeating-linear-gradient(45deg,red 0,blue 10px)","bold","bolder","600","1000","italic","oblique 10deg","underline dotted red","line-through","uppercase","capitalize","nowrap","pre-wrap","break-spaces","center","justify","start","end","-webkit-center","flex","grid","contents","inline-block","table","flow-root","list-item","block !important","10px !important","red!important","1rem 2rem 3rem","auto auto","10px 5%","super","sub","middle","baseline","space-evenly","safe center","stretch","\x00","💥","a b c d e f","((((","))))","\"quoted\"","'single","1 / 2","repeat(3, 1fr)","1fr","minmax(0,1fr)","NaN","Infinity","-Infinity","1e999","999999999999999999999","0x10"]
selectors=["*","div","div > p","div p","div + p","div ~ p","a:hover","a:focus-visible","input:checked","li:nth-child(2n+1)","li:nth-of-type(odd)","p:first-of-type","p::before","p::after","a[href^='http']","a[href$=\".pdf\" i]","[data-x]","[data-x='a b']","[","]","(",")","div,","","{","}",":root",":is(a,b)",":where(a)",":has(img)",":not(.x):not(#y)","html body main > div.card:not(.hidden) a[href]:hover","@weird",">","> p","div >","p:not(","\\","a:link","a:visited","input:disabled:not([type=hidden])","::selection","div:nth-child(","svg|a","*|*","|a",".a.b.c#d","#id.cls","p:lang(en)","p:dir(rtl)","tr:nth-last-child(1)","div:empty","p:only-of-type","button:active","html:not(.js) .x"]
def page(css_rules, inline_pairs):
    body="".join(f'<div style="{p}: {v}"><p>text</p><a href="#">link</a><span>s</span><input value="v"><button>b</button><select><option>o</option></select><textarea>t</textarea><ul><li>x</li></ul><table><tr><td>c</td></tr></table></div>' for p,v in inline_pairs)
    return f"<html><head><style>{css_rules}</style></head><body>{body}<h1>H</h1><label>L</label><img src='x.png' alt='i'></body></html>"
bad=0; total=0
def run(html,label):
    global bad,total
    total+=1
    h.STYLES.clear(); del h.RENDER_ERRORS[:]
    try:
        doc=h.parse_html_to_terminal(html); h._MARKING["form"]=type("M",(),{"_page_mode":True})()
        try: out=str(doc)
        finally: h._MARKING["form"]=None
    except Exception as e:
        bad+=1; print("EXC",label,type(e).__name__,e); traceback.print_exc(limit=3); return
    if h.RENDER_ERRORS:
        bad+=1; print("RENDERERR",label,h.RENDER_ERRORS[:2])
# 1. every prop x value, inline
for p in props:
    run(page("",[(p,v) for v in vals]), f"inline {p}")
# 2. every prop x value, stylesheet rule on every selector kind
for p in props:
    css="".join(f"div{{{p}:{v}}} p{{{p}:{v}}} a{{{p}:{v}}} span,input,button,select,textarea,li,td,h1,label,img{{{p}:{v}}}\n" for v in vals)
    run(page(css,[("color","red")]), f"sheet {p}")
# 3. selectors
for sel in selectors:
    run(page(f"{sel}{{color:red;background:#123;width:10}}",[("color","blue")]), f"selector {sel!r}")
# 4. truncated / malformed stylesheets
for css in ["div{color:red","div{","}}}{{{","@media (min-width:600px){div{color:red}","@import url(nope.css);div{color:red}","@font-face{src:url(x)}div{color:red}","/* unterminated","div{color:red;;;;}","div{;:;}","div{:red}","div{color}","@media{","@supports (display:grid){div{color:red}}","@layer a,b;div{color:red}","div{color:red}/*x*/p{color:blue}","a{background:url(data:image/png;base64,AAAA) #123}",":root{--a:var(--b);--b:var(--a)}div{color:var(--a)}"]:
    run(page(css,[("color","red")]), f"css {css[:30]!r}")
print(f"{total} runs, {bad} failures")
