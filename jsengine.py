# ================================================================== JavaScript engine
# A JavaScript interpreter written in pure Python (no dependencies): lexer, parser, evaluator and
# a standard library (Object, Array, String, Number, Math, JSON, RegExp, Date, Map, Set, Symbol,
# Promise, async/await, generators, timers...). It is wired to the page's DOM further down, so
# <script> tags and onclick="..." attributes run.
#
#   engine = JSEngine()
#   engine.run('console.log([1, 2, 3].map(x => x * 2))')
#
# Also: BigInt, ArrayBuffer / typed arrays / DataView, ES modules (import / export, dynamic import(),
# import maps, top-level await), `with`, Unicode property escapes in RegExp, and web APIs written in
# JavaScript that load on demand: URL, fetch, Blob, FileReader, AbortController, EventTarget, crypto,
# DOMParser, MessageChannel, custom elements ... (see _JS_POLYFILLS).
#
# Not supported: Proxy traps beyond the basics, labelled function declarations, WebAssembly, real
# Workers / WebSockets / IndexedDB (they report that they are unavailable), and strings are Python
# strings (code points, not UTF-16 units).
import math as _jsmath
import re as _jsre
import sys as _jssys
import time as _jstime
import json as _jsjson
import heapq as _jsheapq
import random as _jsrandom
import decimal as _jsdecimal
import calendar as _jscalendar
import datetime as _jsdatetime
import functools as _jsfunctools
import threading as _jsthreading
import urllib.parse as _jsurlparse
import base64 as _jsbase64
from collections import deque as _jsdeque


class JSSyntaxError(Exception):
    def __init__(self, message, line=0, pos=None):
        super().__init__(message)
        self.message, self.line, self.pos = message, line, pos
        self.where = ""                                   # "line 3, column 40: ...text around it..." (filled in by js_parse)


# ---------------------------------------------------------------------------------- lexer
class _Tok:
    __slots__ = ("t", "v", "pos", "end", "line", "nl")

    def __init__(self, t, v, pos, end, line, nl):
        self.t, self.v, self.pos, self.end, self.line, self.nl = t, v, pos, end, line, nl

    def __repr__(self):
        return f"Tok({self.t},{self.v!r})"


_JS_PUNCT = [
    ">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=",
    "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "<<", ">>", "**",
    "{", "}", "(", ")", "[", "]", ";", ",", "<", ">", "+", "-", "*", "/", "%", "&", "|", "^", "!", "~",
    "?", ":", "=", ".",
]
_JS_PUNCT_RE = _jsre.compile("|".join(_jsre.escape(p) for p in _JS_PUNCT))
_JS_NUM_RE = _jsre.compile(
    r"0[xX][0-9a-fA-F_]+n?|0[oO][0-7_]+n?|0[bB][01_]+n?|(?:\d[\d_]*\.?[\d_]*|\.\d[\d_]*)(?:[eE][+-]?\d+)?n?")
_JS_WS_RE = _jsre.compile(r"[ \t\r\f\v\u00a0\ufeff\u2028\u2029\u1680\u2000-\u200a\u202f\u205f\u3000]+")
_JS_REGEX_AFTER = {"return", "typeof", "instanceof", "in", "of", "new", "delete", "void", "throw", "case",
                   "do", "else", "yield", "await"}
_JS_ESC = {"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f", "v": "\v", "0": "\0"}


def _js_is_id_start(c):
    return c.isalpha() or c in "$_" or (ord(c) > 127 and c.isidentifier())


def _js_is_id_part(c):
    return c.isalnum() or c in "$_" or (ord(c) > 127 and ("a" + c).isidentifier())


def _js_read_escape(src, i, line_ref=None):
    """src[i] is the char after a backslash. Returns (text, new_i)."""
    c = src[i]
    if c == "u":
        if src[i + 1] == "{":
            j = src.index("}", i)
            return chr(int(src[i + 2:j], 16)), j + 1
        code = int(src[i + 1:i + 5], 16)
        i += 5
        if 0xD800 <= code < 0xDC00 and src[i:i + 2] == "\\u":           # surrogate pair
            low = int(src[i + 2:i + 6], 16)
            if 0xDC00 <= low < 0xE000:
                return chr(0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)), i + 6
        return chr(code), i
    if c == "x":
        return chr(int(src[i + 1:i + 3], 16)), i + 3
    if c == "\r":
        return "", i + 2 if src[i + 1:i + 2] == "\n" else i + 1
    if c == "\n" or c in "\u2028\u2029":
        return "", i + 1
    if c == "0" and not src[i + 1:i + 2].isdigit():
        return "\0", i + 1
    return _JS_ESC.get(c, c), i + 1


def _js_scan_braces(src, i):
    """src[i] is just after '${'. Returns the index of the matching '}'."""
    depth, n = 1, len(src)
    while i < n:
        c = src[i]
        if c in "'\"":
            i += 1
            while i < n and src[i] != c:
                i += 2 if src[i] == "\\" else 1
        elif c == "`":
            i = _js_scan_template_end(src, i + 1)
            continue
        elif c == "/" and src[i + 1:i + 2] == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif c == "/" and src[i + 1:i + 2] == "*":
            i = src.index("*/", i + 2) + 1
        elif c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise JSSyntaxError("unterminated template expression")


def _js_scan_template_end(src, i):
    """src[i] is just after the opening backtick. Returns the index just past the closing one."""
    n = len(src)
    while i < n:
        c = src[i]
        if c == "\\":
            i += 2
        elif c == "`":
            return i + 1
        elif c == "$" and src[i + 1:i + 2] == "{":
            i = _js_scan_braces(src, i + 2) + 1
        else:
            i += 1
    raise JSSyntaxError("unterminated template literal")


def _js_tokenize(src):
    toks, i, n, line, nl = [], 0, len(src), 1, False
    paren_stack, cond_closers = [], set()      # `if (x) /re/.test(y)`: a `)` that ends a condition allows a regex
    if src.startswith("#!"):
        while i < n and src[i] != "\n":
            i += 1
    while True:
        # whitespace and comments
        while i < n:
            c = src[i]
            if c == "\n":
                line += 1
                nl = True
                i += 1
            elif c in "\r":
                nl = True
                i += 1
            elif c == "/" and src[i + 1:i + 2] == "/":
                while i < n and src[i] not in "\n\r":
                    i += 1
            elif c == "/" and src[i + 1:i + 2] == "*":
                j = src.find("*/", i + 2)
                if j == -1:
                    raise JSSyntaxError("unterminated comment", line)
                chunk = src[i:j]
                if "\n" in chunk:
                    line += chunk.count("\n")
                    nl = True
                i = j + 2
            else:
                m = _JS_WS_RE.match(src, i)
                if not m:
                    break
                i = m.end()
        if i >= n:
            toks.append(_Tok("eof", None, n, n, line, nl))
            return toks
        c, start = src[i], i
        prev = toks[-1] if toks else None
        if _js_is_id_start(c) or c == "\\":
            j = i + 1
            while j < n and _js_is_id_part(src[j]):
                j += 1
            toks.append(_Tok("name", src[i:j], start, j, line, nl))
            i = j
        elif c.isdigit() or (c == "." and src[i + 1:i + 2].isdigit()):
            m = _JS_NUM_RE.match(src, i)
            text = m.group(0).replace("_", "")
            is_big = text.endswith("n")
            if is_big:
                text = text[:-1]
            low = text.lower()
            if low.startswith("0x"):
                value = int(text[2:], 16)
            elif low.startswith("0o"):
                value = int(text[2:], 8)
            elif low.startswith("0b"):
                value = int(text[2:], 2)
            else:
                value = int(text) if is_big and text.isdigit() else float(text)
            value = JSBigInt(value) if is_big else float(value)
            toks.append(_Tok("num", value, start, m.end(), line, nl))
            i = m.end()
        elif c in "'\"":
            i += 1
            out = []
            while True:
                if i >= n or src[i] in "\n\r":
                    raise JSSyntaxError("Invalid or unexpected token", line, i)
                d = src[i]
                if d == c:
                    i += 1
                    break
                if d == "\\":
                    text, i = _js_read_escape(src, i + 1)
                    if src[i - 1:i] == "\n":
                        line += 1
                    out.append(text)
                else:
                    out.append(d)
                    i += 1
            toks.append(_Tok("str", "".join(out), start, i, line, nl))
        elif c == "`":
            cooked, raw, exprs = [], [], []
            i += 1
            cur_c, cur_r = [], []
            while True:
                if i >= n:
                    raise JSSyntaxError("Unterminated template literal", line)
                d = src[i]
                if d == "`":
                    i += 1
                    break
                if d == "\\":
                    text, j = _js_read_escape(src, i + 1)
                    cur_c.append(text)
                    cur_r.append(src[i:j])
                    i = j
                elif d == "$" and src[i + 1:i + 2] == "{":
                    j = _js_scan_braces(src, i + 2)
                    cooked.append("".join(cur_c)); raw.append("".join(cur_r))
                    cur_c, cur_r = [], []
                    exprs.append(src[i + 2:j])
                    line += src[i:j].count("\n")
                    i = j + 1
                else:
                    if d == "\n":
                        line += 1
                    if d == "\r":
                        i += 2 if src[i + 1:i + 2] == "\n" else 1
                        cur_c.append("\n"); cur_r.append("\n")
                        continue
                    cur_c.append(d); cur_r.append(d)
                    i += 1
            cooked.append("".join(cur_c)); raw.append("".join(cur_r))
            toks.append(_Tok("tmpl", (cooked, raw, exprs), start, i, line, nl))
        elif c == "#" and i + 1 < n and _js_is_id_start(src[i + 1]):
            j = i + 2
            while j < n and _js_is_id_part(src[j]):
                j += 1
            toks.append(_Tok("priv", src[i:j], start, j, line, nl))
            i = j
        elif c == "/" and _js_regex_allowed(prev, cond_closers):
            j, in_class = i + 1, False
            while True:
                if j >= n or src[j] == "\n":
                    raise JSSyntaxError("Invalid regular expression: missing /", line)
                d = src[j]
                if d == "\\":
                    j += 2
                    continue
                if d == "[":
                    in_class = True
                elif d == "]":
                    in_class = False
                elif d == "/" and not in_class:
                    break
                j += 1
            pattern = src[i + 1:j]
            k = j + 1
            while k < n and _js_is_id_part(src[k]):
                k += 1
            toks.append(_Tok("regex", (pattern, src[j + 1:k]), start, k, line, nl))
            i = k
        else:
            m = _JS_PUNCT_RE.match(src, i)
            if not m:
                raise JSSyntaxError(f"Invalid or unexpected token {c!r}", line, i)
            p = m.group(0)
            if p == "?." and src[i + 2:i + 3].isdigit():
                p = "?"
            if p == "(":
                paren_stack.append(prev is not None and prev.t == "name" and prev.v in ("if", "while", "for", "with"))
            elif p == ")" and paren_stack and paren_stack.pop():
                cond_closers.add(start)
            toks.append(_Tok("punct", p, start, start + len(p), line, nl))
            i = start + len(p)
        nl = False


def _js_regex_allowed(prev, cond_closers=()):
    if prev is None:
        return True
    if prev.t == "punct" and prev.v == ")" and prev.pos in cond_closers:
        return True
    if prev.t in ("num", "str", "tmpl", "regex", "priv"):
        return False
    if prev.t == "name":
        return prev.v in _JS_REGEX_AFTER
    return prev.v not in (")", "]", "}")


# ----------------------------------------------------------------------------------- AST
class JSNode:
    def __init__(self, type, **kw):
        self.type = type
        self.__dict__.update(kw)

    def __repr__(self):
        return f"<{self.type} {({k: v for k, v in self.__dict__.items() if k != 'type'})}>"


_JS_KEYWORDS = {
    "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else",
    "export", "extends", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "return",
    "super", "switch", "this", "throw", "try", "typeof", "var", "void", "while", "with", "null", "true",
    "false", "enum",
}
_JS_ASSIGN_OPS = {"=", "+=", "-=", "*=", "/=", "%=", "**=", "<<=", ">>=", ">>>=", "&=", "|=", "^=", "&&=", "||=", "??="}
_JS_BINARY_PREC = {
    "??": 1, "||": 2, "&&": 3, "|": 4, "^": 5, "&": 6,
    "==": 7, "!=": 7, "===": 7, "!==": 7,
    "<": 8, ">": 8, "<=": 8, ">=": 8, "instanceof": 8, "in": 8,
    "<<": 9, ">>": 9, ">>>": 9, "+": 10, "-": 10, "*": 11, "/": 11, "%": 11, "**": 12,
}


class _FnCtx:
    def __init__(self, is_async=False, is_gen=False, is_arrow=False, strict=False):
        self.is_async, self.is_gen, self.is_arrow, self.strict = is_async, is_gen, is_arrow, strict
        self.vars = {}                  # var-declared names (ordered)
        self.uses_args = False
        self.uses_this = False


class _BlockCtx:
    def __init__(self):
        self.lex = []                   # [(name, kind)]  let / const / class
        self.funcs = []                 # hoisted function declarations


def _js_bound_names(pattern, out=None):
    out = [] if out is None else out
    t = pattern.type
    if t == "Ident":
        out.append(pattern.name)
    elif t == "AssignPattern":
        _js_bound_names(pattern.target, out)
    elif t == "RestElement":
        _js_bound_names(pattern.target, out)
    elif t == "ArrayPattern":
        for el in pattern.elements:
            if el is not None:
                _js_bound_names(el, out)
    elif t == "ObjectPattern":
        for prop in pattern.props:
            _js_bound_names(prop[1], out)
        if pattern.rest is not None:
            _js_bound_names(pattern.rest, out)
    return out


class JSParser:
    def __init__(self, src, is_async=False, is_gen=False, in_function=False, strict=False, module=False):
        self.src = src
        self.toks = _js_tokenize(src)
        self.i = 0
        self.module = module
        self.fn = _FnCtx(is_async or module, is_gen, False, strict or module)      # modules are strict and allow top-level await
        self.root_fn = self.fn
        self.module_info = {"imports": [], "exports_local": {}, "exports_from": [], "stars": [], "requests": [], "has_tla": False} if module else None
        self.blocks = [_BlockCtx()]
        self.no_in = False
        self.in_function = in_function
        self.in_class_field = False

    # -- token helpers --------------------------------------------------------------
    @property
    def tok(self):
        return self.toks[self.i]

    def peek(self, k=1):
        return self.toks[min(self.i + k, len(self.toks) - 1)]

    def error(self, message=None, tok=None):
        tok = tok or self.tok
        if message is None:
            if tok.t == "eof":
                message = "Unexpected end of input"
            elif tok.t == "str":
                message = "Unexpected string"
            elif tok.t == "num":
                message = "Unexpected number"
            else:
                message = f"Unexpected token '{tok.v}'"
        raise JSSyntaxError(message, tok.line, tok.pos)

    def next(self):
        t = self.toks[self.i]
        if t.t != "eof":
            self.i += 1
        return t

    def is_p(self, value):
        t = self.tok
        return t.t == "punct" and t.v == value

    def is_name(self, value):
        t = self.tok
        return t.t == "name" and t.v == value

    def eat_p(self, value):
        if self.is_p(value):
            self.i += 1
            return True
        return False

    def eat_name(self, value):
        if self.is_name(value):
            self.i += 1
            return True
        return False

    def expect_p(self, value):
        if not self.eat_p(value):
            self.error()

    def expect_name(self, value):
        if not self.eat_name(value):
            self.error()

    def semicolon(self):
        if self.eat_p(";"):
            return
        t = self.tok
        if t.t == "eof" or t.nl or (t.t == "punct" and t.v == "}"):
            return
        self.error()

    def ident_name(self):
        """Any identifier-like token, including reserved words (for property names)."""
        t = self.tok
        if t.t != "name":
            self.error()
        self.i += 1
        return t.v

    def binding_ident(self):
        t = self.tok
        if t.t != "name" or (t.v in _JS_KEYWORDS):
            self.error()
        self.i += 1
        if t.v == "arguments":
            self.fn.uses_args = True
        return t.v

    # -- program ---------------------------------------------------------------------
    def parse_program(self):
        body = []
        self.directives(body)
        while self.tok.t != "eof":
            body.append(self.statement())
        block = self.blocks[0]
        return JSNode("Program", body=body, vars=list(self.fn.vars), lex=block.lex, funcs=block.funcs,
                      strict=self.fn.strict, uses_args=self.fn.uses_args, module=self.module_info)

    def directives(self, body):
        t = self.tok
        if t.t == "str" and t.v == "use strict" and self.peek().v in (";", "}") or \
                (t.t == "str" and t.v == "use strict" and self.peek().nl):
            self.fn.strict = True

    # -- statements -------------------------------------------------------------------
    def statement(self):
        t = self.tok
        if t.t == "punct":
            if t.v == "{":
                return self.block()
            if t.v == ";":
                self.i += 1
                return JSNode("Empty")
        elif t.t == "name":
            v = t.v
            if v in ("var", "const") or (v == "let" and self.let_is_declaration()):
                node = self.var_declaration(v)
                self.semicolon()
                return node
            if v == "function":
                return self.function_declaration()
            if v == "async" and self.peek().v == "function" and not self.peek().nl:
                return self.function_declaration()
            if v == "class":
                return self.class_declaration()
            if v == "if":
                return self.if_statement()
            if v == "for":
                return self.for_statement()
            if v == "while":
                self.i += 1
                self.expect_p("(")
                test = self.expression()
                self.expect_p(")")
                return JSNode("While", test=test, body=self.statement())
            if v == "with":
                if self.fn.strict:
                    raise self.error("Strict mode code may not include a with statement")
                self.i += 1
                self.expect_p("(")
                obj = self.expression()
                self.expect_p(")")
                return JSNode("With", obj=obj, body=self.statement())
            if v == "do":
                self.i += 1
                body = self.statement()
                self.expect_name("while")
                self.expect_p("(")
                test = self.expression()
                self.expect_p(")")
                self.eat_p(";")
                return JSNode("DoWhile", test=test, body=body)
            if v == "return":
                self.i += 1
                arg = None
                if not (self.is_p(";") or self.is_p("}") or self.tok.t == "eof" or self.tok.nl):
                    arg = self.expression()
                self.semicolon()
                return JSNode("Return", arg=arg)
            if v in ("break", "continue"):
                self.i += 1
                label = None
                if self.tok.t == "name" and not self.tok.nl and self.tok.v not in _JS_KEYWORDS:
                    label = self.next().v
                self.semicolon()
                return JSNode("Break" if v == "break" else "Continue", label=label)
            if v == "throw":
                self.i += 1
                if self.tok.nl:
                    self.error("Illegal newline after throw")
                arg = self.expression()
                self.semicolon()
                return JSNode("Throw", arg=arg)
            if v == "try":
                return self.try_statement()
            if v == "switch":
                return self.switch_statement()
            if v == "debugger":
                self.i += 1
                self.semicolon()
                return JSNode("Empty")
            if v == "import" and self.peek().v not in ("(", "."):
                if not self.module:
                    self.error("Cannot use import statement outside a module")
                return self.import_declaration()
            if v == "export":
                if not self.module:
                    self.error("Unexpected token 'export'")
                return self.export_declaration()
            if v not in _JS_KEYWORDS and self.peek().t == "punct" and self.peek().v == ":":
                label = self.next().v
                self.i += 1
                return JSNode("Labeled", label=label, body=self.statement())
        expr = self.expression()
        self.semicolon()
        return JSNode("ExprStmt", expr=expr)

    def let_is_declaration(self):
        n = self.peek()
        return n.t == "name" and n.v not in ("in", "of", "instanceof") or (n.t == "punct" and n.v in ("[", "{"))

    def block(self):
        self.expect_p("{")
        ctx = _BlockCtx()
        self.blocks.append(ctx)
        body = []
        while not self.is_p("}"):
            if self.tok.t == "eof":
                self.error()
            body.append(self.statement())
        self.i += 1
        self.blocks.pop()
        return JSNode("Block", body=body, lex=ctx.lex, funcs=ctx.funcs)

    def var_declaration(self, kind, no_in=False):
        self.i += 1
        decls = []
        old = self.no_in
        self.no_in = no_in
        while True:
            target = self.binding_pattern()
            init = None
            if self.eat_p("="):
                init = self.assignment()
            decls.append((target, init))
            for name in _js_bound_names(target):
                if kind == "var":
                    self.fn.vars[name] = True
                else:
                    self.blocks[-1].lex.append((name, kind))
            if not self.eat_p(","):
                break
        self.no_in = old
        return JSNode("VarDecl", kind=kind, decls=decls)

    def if_statement(self):
        self.i += 1
        self.expect_p("(")
        test = self.expression()
        self.expect_p(")")
        cons = self.statement()
        alt = self.statement() if self.eat_name("else") else None
        return JSNode("If", test=test, cons=cons, alt=alt)

    def for_statement(self):
        self.i += 1
        is_await = self.eat_name("await")
        if is_await and self.module and self.fn is self.root_fn:
            self.module_info["has_tla"] = True
        self.expect_p("(")
        ctx = _BlockCtx()
        self.blocks.append(ctx)
        init = None
        if self.is_p(";"):
            pass
        elif self.is_name("var") or self.is_name("const") or (self.is_name("let") and self.let_is_declaration()):
            kind = self.tok.v
            init = self.var_declaration(kind, no_in=True)
            if (self.is_name("of") or self.is_name("in")) and len(init.decls) == 1 and init.decls[0][1] is None:
                return self.for_in_of(init, ctx, is_await)
        else:
            old = self.no_in
            self.no_in = True
            expr = self.expression()
            self.no_in = old
            if self.is_name("of") or self.is_name("in"):
                return self.for_in_of(self.to_pattern(expr), ctx, is_await)
            init = JSNode("ExprStmt", expr=expr)
        self.expect_p(";")
        test = None if self.is_p(";") else self.expression()
        self.expect_p(";")
        update = None if self.is_p(")") else self.expression()
        self.expect_p(")")
        body = self.statement()
        self.blocks.pop()
        return JSNode("For", init=init, test=test, update=update, body=body, lex=ctx.lex)

    def for_in_of(self, left, ctx, is_await):
        kind = "ForIn" if self.next().v == "in" else "ForOf"
        right = self.assignment() if kind == "ForOf" else self.expression()
        self.expect_p(")")
        body = self.statement()
        self.blocks.pop()
        return JSNode(kind, left=left, right=right, body=body, lex=ctx.lex, is_await=is_await)

    def try_statement(self):
        self.i += 1
        block = self.block()
        param = handler = final = None
        if self.eat_name("catch"):
            if self.eat_p("("):
                param = self.binding_pattern()
                self.expect_p(")")
            handler = self.block()
        if self.eat_name("finally"):
            final = self.block()
        if handler is None and final is None:
            self.error("Missing catch or finally after try")
        return JSNode("Try", block=block, param=param, handler=handler, final=final)

    def switch_statement(self):
        self.i += 1
        self.expect_p("(")
        disc = self.expression()
        self.expect_p(")")
        self.expect_p("{")
        ctx = _BlockCtx()
        self.blocks.append(ctx)
        cases = []
        while not self.eat_p("}"):
            if self.eat_name("default"):
                test = None
            else:
                self.expect_name("case")
                test = self.expression()
            self.expect_p(":")
            body = []
            while not (self.is_name("case") or self.is_name("default") or self.is_p("}")):
                body.append(self.statement())
            cases.append((test, body))
        self.blocks.pop()
        return JSNode("Switch", disc=disc, cases=cases, lex=ctx.lex, funcs=ctx.funcs)

    # -- functions ---------------------------------------------------------------------
    def function_declaration(self):
        is_async = self.eat_name("async")
        start = self.tok
        self.i += 1                                             # `function`
        is_gen = self.eat_p("*")
        name = self.binding_ident()
        func = self.function_rest(name, is_async, is_gen, start)
        self.blocks[-1].funcs.append(func)
        return JSNode("FuncDecl", func=func)

    def function_rest(self, name, is_async, is_gen, start_tok, kind="function", no_params=False):
        outer = self.fn
        self.fn = _FnCtx(is_async, is_gen, False, outer.strict)
        self.blocks.append(_BlockCtx())
        old_no_in, self.no_in = self.no_in, False
        params = [] if no_params else self.parameters()          # a class `static { ... }` block has none
        body, ctx = self.function_body()
        end = self.toks[self.i - 1].end
        node = self.make_func(name, params, body, ctx, is_async, is_gen, False, False, kind, start_tok, end)
        self.blocks.pop()
        self.no_in = old_no_in
        self.fn = outer
        return node

    def make_func(self, name, params, body, ctx, is_async, is_gen, is_arrow, expr_body, kind, start_tok, end):
        fn = self.fn
        return JSNode("Func", name=name, params=params, body=body, lex=ctx.lex, funcs=ctx.funcs,
                      vars=list(fn.vars), is_async=is_async, is_gen=is_gen, is_arrow=is_arrow,
                      expr_body=expr_body, kind=kind, strict=fn.strict, uses_args=fn.uses_args,
                      src=self.src[start_tok.pos:end])

    def parameters(self):
        self.expect_p("(")
        params = []
        while not self.is_p(")"):
            if self.eat_p("..."):
                params.append(JSNode("RestElement", target=self.binding_pattern()))
            else:
                params.append(self.binding_element())
            if not self.eat_p(","):
                break
        self.expect_p(")")
        return params

    def function_body(self):
        self.expect_p("{")
        body = []
        self.directives(body)
        while not self.is_p("}"):
            if self.tok.t == "eof":
                self.error()
            body.append(self.statement())
        self.i += 1
        return body, self.blocks[-1]

    def binding_element(self):
        target = self.binding_pattern()
        if self.eat_p("="):
            return JSNode("AssignPattern", target=target, default=self.assignment())
        return target

    def binding_pattern(self):
        if self.is_p("["):
            self.i += 1
            elements, rest = [], None
            while not self.is_p("]"):
                if self.is_p(","):
                    self.i += 1
                    elements.append(None)
                    continue
                if self.eat_p("..."):
                    rest = self.binding_pattern()
                    break
                elements.append(self.binding_element())
                if not self.eat_p(","):
                    break
            self.expect_p("]")
            if rest is not None:
                elements.append(JSNode("RestElement", target=rest))
            return JSNode("ArrayPattern", elements=elements)
        if self.is_p("{"):
            self.i += 1
            props, rest = [], None
            while not self.is_p("}"):
                if self.eat_p("..."):
                    rest = self.binding_pattern()
                    break
                key, computed = self.property_key()
                if self.eat_p(":"):
                    value = self.binding_element()
                else:
                    if computed or not isinstance(key, str):
                        self.error()
                    value = JSNode("Ident", name=key)
                    if key in _JS_KEYWORDS:
                        self.error()
                    if self.eat_p("="):
                        value = JSNode("AssignPattern", target=value, default=self.assignment())
                props.append(((key, computed), value))
                if not self.eat_p(","):
                    break
            self.expect_p("}")
            return JSNode("ObjectPattern", props=props, rest=rest)
        return JSNode("Ident", name=self.binding_ident())

    def property_key(self):
        """Returns (key, computed): key is a str for plain keys or a node for computed ones."""
        t = self.tok
        if t.t == "name":
            self.i += 1
            return t.v, False
        if t.t == "str":
            self.i += 1
            return t.v, False
        if t.t == "num":
            self.i += 1
            return _js_num_to_key(t.v), False
        if t.t == "priv":
            self.i += 1
            return t.v, False
        if self.eat_p("["):
            old, self.no_in = self.no_in, False
            expr = self.assignment()
            self.no_in = old
            self.expect_p("]")
            return expr, True
        self.error()

    # -- classes ---------------------------------------------------------------------------
    def class_declaration(self):
        node = self.class_expression(True)
        self.blocks[-1].lex.append((node.name, "class"))
        return JSNode("ClassDecl", cls=node)

    def class_expression(self, need_name=False):
        start = self.tok
        self.expect_name("class")
        name = None
        if self.tok.t == "name" and self.tok.v != "extends":
            name = self.binding_ident()
        elif need_name:
            self.error()
        superclass = None
        if self.eat_name("extends"):
            superclass = self.lhs_expression()
        self.expect_p("{")
        outer_strict = self.fn.strict
        self.fn.strict = True
        members, ctor = [], None
        while not self.eat_p("}"):
            if self.eat_p(";"):
                continue
            m = self.class_member()
            if m.kind == "constructor":
                ctor = m.value
            else:
                members.append(m)
        self.fn.strict = outer_strict
        return JSNode("Class", name=name, superclass=superclass, ctor=ctor, members=members,
                      src=self.src[start.pos:self.toks[self.i - 1].end])

    def class_member(self):
        start = self.tok
        is_static = False
        if self.is_name("static") and not (self.peek().v in ("(", "=", ";", "}") and self.peek().t == "punct"):
            self.i += 1
            is_static = True
            if self.is_p("{"):                                          # static initialisation block
                func = self.function_rest(None, False, False, start, "method", no_params=True)
                return JSNode("ClassMember", kind="static_block", key=None, computed=False, static=True, value=func)
        is_async = is_gen = False
        kind = "method"
        if self.is_name("async") and not self.peek().nl and not (self.peek().t == "punct" and self.peek().v in ("(", "=", ";", "}")):
            self.i += 1
            is_async = True
        if self.eat_p("*"):
            is_gen = True
        if (self.is_name("get") or self.is_name("set")) and not (self.peek().t == "punct" and self.peek().v in ("(", "=", ";", "}")):
            kind = self.next().v
        key, computed = self.property_key()
        if self.is_p("("):
            fkind = "method"
            func = self.function_rest(key if isinstance(key, str) else None, is_async, is_gen, start, fkind)
            if not is_static and not computed and key == "constructor" and kind == "method":
                func.kind = "constructor"
                return JSNode("ClassMember", kind="constructor", key=key, computed=False, static=False, value=func)
            return JSNode("ClassMember", kind=kind, key=key, computed=computed, static=is_static, value=func)
        # a field:  name = value;
        value = None
        if self.eat_p("="):
            outer = self.fn
            self.fn = _FnCtx(False, False, False, True)
            self.blocks.append(_BlockCtx())
            expr = self.assignment()
            ctx = self.blocks.pop()
            value = self.make_func(None, [], expr, ctx, False, False, False, True, "field", start, self.toks[self.i - 1].end)
            self.fn = outer
        self.semicolon()
        return JSNode("ClassMember", kind="field", key=key, computed=computed, static=is_static, value=value)

    # -- expressions ---------------------------------------------------------------------------
    def expression(self):
        expr = self.assignment()
        if self.is_p(","):
            exprs = [expr]
            while self.eat_p(","):
                exprs.append(self.assignment())
            return JSNode("Seq", exprs=exprs)
        return expr

    def is_arrow_start(self):
        t = self.tok
        if t.t == "name":
            if t.v == "async" and not self.peek().nl:
                n = self.peek()
                if n.t == "name" and n.v not in _JS_KEYWORDS and self.peek(2).v == "=>" and self.peek(2).t == "punct":
                    return True
                if n.t == "punct" and n.v == "(":
                    close = self.matching_paren(self.i + 1)
                    nxt = self.toks[close + 1]
                    return nxt.t == "punct" and nxt.v == "=>" and not nxt.nl
            if t.v not in _JS_KEYWORDS:
                n = self.peek()
                return n.t == "punct" and n.v == "=>" and not n.nl
            return False
        if t.t == "punct" and t.v == "(":
            close = self.matching_paren(self.i)
            nxt = self.toks[min(close + 1, len(self.toks) - 1)]
            return nxt.t == "punct" and nxt.v == "=>" and not nxt.nl
        return False

    def matching_paren(self, i):
        depth = 0
        while i < len(self.toks):
            t = self.toks[i]
            if t.t == "punct":
                if t.v in "([{":
                    depth += 1
                elif t.v in ")]}":
                    depth -= 1
                    if depth == 0:
                        return i
            elif t.t == "eof":
                return i
            i += 1
        return i

    def arrow_function(self):
        start = self.tok
        is_async = False
        if self.is_name("async") and not (self.peek().t == "punct" and self.peek().v == "=>"):
            self.i += 1
            is_async = True
        outer = self.fn
        self.fn = _FnCtx(is_async, False, True, outer.strict)
        # arrows see the enclosing `arguments`/`this`
        self.blocks.append(_BlockCtx())
        if self.is_p("("):
            params = self.parameters()
        else:
            params = [JSNode("Ident", name=self.binding_ident())]
        self.expect_p("=>")
        old_no_in = self.no_in
        if self.is_p("{"):
            self.no_in = False
            body, ctx = self.function_body()
            expr_body = False
        else:
            body = self.assignment()
            ctx = self.blocks[-1]
            expr_body = True
        self.no_in = old_no_in
        end = self.toks[self.i - 1].end
        node = self.make_func(None, params, body, ctx, is_async, False, True, expr_body, "arrow", start, end)
        if self.fn.uses_args:
            outer.uses_args = True
        self.blocks.pop()
        self.fn = outer
        return node

    def assignment(self):
        t = self.tok
        if self.is_arrow_start():
            return self.arrow_function()
        if t.t == "name" and t.v == "yield" and self.fn.is_gen:
            self.i += 1
            delegate = False
            arg = None
            if not self.tok.nl and not (self.tok.t == "punct" and self.tok.v in (")", "]", "}", ",", ";", ":")) and self.tok.t != "eof":
                delegate = self.eat_p("*")
                arg = self.assignment()
            return JSNode("Yield", arg=arg, delegate=delegate)
        left = self.conditional()
        t = self.tok
        if t.t == "punct" and t.v in _JS_ASSIGN_OPS:
            op = t.v
            if op == "=":
                target = self.to_pattern(left)
            else:
                if left.type not in ("Ident", "Member"):
                    self.error("Invalid left-hand side in assignment")
                target = left
            self.i += 1
            value = self.assignment()
            return JSNode("Assign", op=op, target=target, value=value)
        return left

    def to_pattern(self, node):
        """Reinterpret an expression (array / object literal ...) as an assignment target."""
        t = node.type
        if t in ("Ident", "Member"):
            return node
        if t == "Array":
            elements = []
            for el in node.elements:
                if el is None:
                    elements.append(None)
                elif el.type == "Spread":
                    elements.append(JSNode("RestElement", target=self.to_pattern(el.arg)))
                else:
                    elements.append(self.to_pattern(el))
            return JSNode("ArrayPattern", elements=elements)
        if t == "Object":
            props, rest = [], None
            for p in node.props:
                if p.kind == "spread":
                    rest = self.to_pattern(p.value)
                elif p.kind == "init":
                    value = p.value
                    if p.shorthand_default is not None:
                        value = JSNode("AssignPattern", target=value, default=p.shorthand_default)
                    else:
                        value = self.to_pattern(value)
                    props.append(((p.key, p.computed), value))
                else:
                    self.error("Invalid destructuring assignment target")
            return JSNode("ObjectPattern", props=props, rest=rest)
        if t == "Assign" and node.op == "=":
            return JSNode("AssignPattern", target=self.to_pattern(node.target), default=node.value)
        if t == "AssignPattern":
            return node
        if t == "Paren":
            return self.to_pattern(node.expr)
        self.error("Invalid left-hand side in assignment")

    def conditional(self):
        test = self.binary(0)
        if self.eat_p("?"):
            old, self.no_in = self.no_in, False
            cons = self.assignment()
            self.no_in = old
            self.expect_p(":")
            alt = self.assignment()
            return JSNode("Cond", test=test, cons=cons, alt=alt)
        return test

    def binary(self, min_prec):
        left = self.unary()
        while True:
            t = self.tok
            if t.t == "punct" or (t.t == "name" and t.v in ("instanceof", "in")):
                op = t.v
            else:
                break
            prec = _JS_BINARY_PREC.get(op)
            if prec is None or prec <= min_prec or (op == "in" and self.no_in):
                if not (op == "**" and prec is not None and prec == min_prec and False):
                    break
            self.i += 1
            right = self.binary(prec - 1 if op == "**" else prec)
            if op in ("&&", "||", "??"):
                left = JSNode("Logical", op=op, left=left, right=right)
            else:
                left = JSNode("Binary", op=op, left=left, right=right)
        return left

    def unary(self):
        t = self.tok
        if t.t == "punct" and t.v in ("!", "~", "+", "-"):
            self.i += 1
            return JSNode("Unary", op=t.v, arg=self.unary())
        if t.t == "punct" and t.v in ("++", "--"):
            self.i += 1
            arg = self.unary()
            if arg.type not in ("Ident", "Member"):
                self.error("Invalid left-hand side expression in prefix operation")
            return JSNode("Update", op=t.v, prefix=True, arg=arg)
        if t.t == "name":
            if t.v in ("typeof", "void", "delete"):
                self.i += 1
                return JSNode("Unary", op=t.v, arg=self.unary())
            if t.v == "await" and self.fn.is_async:
                self.i += 1
                if self.module and self.fn is self.root_fn:
                    self.module_info["has_tla"] = True
                return JSNode("Await", arg=self.unary())
        expr = self.lhs_expression()
        t = self.tok
        if t.t == "punct" and t.v in ("++", "--") and not t.nl:
            if expr.type not in ("Ident", "Member"):
                self.error("Invalid left-hand side expression in postfix operation")
            self.i += 1
            return JSNode("Update", op=t.v, prefix=False, arg=expr)
        return expr

    def arguments(self):
        self.expect_p("(")
        args = []
        old, self.no_in = self.no_in, False
        while not self.is_p(")"):
            if self.eat_p("..."):
                args.append(JSNode("Spread", arg=self.assignment()))
            else:
                args.append(self.assignment())
            if not self.eat_p(","):
                break
        self.no_in = old
        self.expect_p(")")
        return args

    def lhs_expression(self):
        t = self.tok
        if t.t == "name" and t.v == "new":
            expr = self.new_expression()
        elif t.t == "name" and t.v == "super":
            self.i += 1
            if self.is_p("("):
                expr = JSNode("Super")
            else:
                expr = JSNode("Super")
        else:
            expr = self.primary()
        chained = False
        while True:
            t = self.tok
            if t.t == "punct":
                if t.v == ".":
                    self.i += 1
                    t2 = self.tok
                    if t2.t == "priv":
                        self.i += 1
                        expr = JSNode("Member", obj=expr, prop=t2.v, computed=False, optional=False)
                    else:
                        expr = JSNode("Member", obj=expr, prop=self.ident_name(), computed=False, optional=False)
                    continue
                if t.v == "?.":
                    self.i += 1
                    chained = True
                    if self.is_p("("):
                        expr = JSNode("Call", callee=expr, args=self.arguments(), optional=True)
                    elif self.is_p("["):
                        self.i += 1
                        old, self.no_in = self.no_in, False
                        prop = self.expression()
                        self.no_in = old
                        self.expect_p("]")
                        expr = JSNode("Member", obj=expr, prop=prop, computed=True, optional=True)
                    else:
                        t2 = self.tok
                        name = t2.v if t2.t == "priv" else None
                        if name is not None:
                            self.i += 1
                        else:
                            name = self.ident_name()
                        expr = JSNode("Member", obj=expr, prop=name, computed=False, optional=True)
                    continue
                if t.v == "[":
                    self.i += 1
                    old, self.no_in = self.no_in, False
                    prop = self.expression()
                    self.no_in = old
                    self.expect_p("]")
                    expr = JSNode("Member", obj=expr, prop=prop, computed=True, optional=False)
                    continue
                if t.v == "(":
                    expr = JSNode("Call", callee=expr, args=self.arguments(), optional=False)
                    continue
            elif t.t == "tmpl":
                self.i += 1
                expr = JSNode("TaggedTemplate", tag=expr, quasi=self.template_node(t))
                continue
            break
        if chained:
            expr = JSNode("Chain", expr=expr)
        return expr

    def new_expression(self):
        self.i += 1                                             # new
        if self.is_p("."):
            self.i += 1
            self.expect_name("target")
            return JSNode("NewTarget")
        if self.is_name("new"):
            callee = self.new_expression()
        else:
            callee = self.primary()
        while True:
            if self.eat_p("."):
                t2 = self.tok
                if t2.t == "priv":
                    self.i += 1
                    callee = JSNode("Member", obj=callee, prop=t2.v, computed=False, optional=False)
                else:
                    callee = JSNode("Member", obj=callee, prop=self.ident_name(), computed=False, optional=False)
            elif self.is_p("["):
                self.i += 1
                prop = self.expression()
                self.expect_p("]")
                callee = JSNode("Member", obj=callee, prop=prop, computed=True, optional=False)
            else:
                break
        args = self.arguments() if self.is_p("(") else []
        return JSNode("New", callee=callee, args=args)

    def template_node(self, t):
        cooked, raw, sources = t.v
        exprs = []
        for src in sources:
            sub = JSParser(src, self.fn.is_async, self.fn.is_gen, self.in_function, self.fn.strict)
            sub.fn = self.fn
            sub.blocks = self.blocks
            e = sub.expression()
            if sub.tok.t != "eof":
                sub.error()
            exprs.append(e)
        return JSNode("Template", cooked=cooked, raw=raw, exprs=exprs)

    # -- modules: import / export -------------------------------------------------------------------------------
    def module_name(self):
        """An import / export name: an identifier (reserved words allowed) or a string."""
        t = self.tok
        if t.t == "str":
            self.i += 1
            return t.v
        return self.ident_name()

    def module_source(self):
        t = self.tok
        if t.t != "str":
            self.error()
        self.i += 1
        if t.v not in self.module_info["requests"]:
            self.module_info["requests"].append(t.v)
        if (self.is_name("with") or self.is_name("assert")) and self.peek().v == "{":      # import attributes: parsed, ignored
            self.i += 1
            depth = 0
            while True:
                tk = self.next()
                if tk.t == "punct" and tk.v == "{":
                    depth += 1
                elif tk.t == "punct" and tk.v == "}":
                    depth -= 1
                    if depth == 0:
                        break
                elif tk.t == "eof":
                    self.error()
        return t.v

    def import_declaration(self):
        self.i += 1                                              # `import`
        info = self.module_info
        if self.tok.t == "str":                                  # import "module";
            source = self.module_source()
            self.semicolon()
            info["imports"].append((source, []))
            return JSNode("Empty")
        specs = []
        if self.tok.t == "name" and not self.is_p("{"):
            specs.append(("default", self.binding_ident()))
            if not self.eat_p(","):
                self.expect_name("from")
                source = self.module_source()
                self.semicolon()
                info["imports"].append((source, specs))
                return JSNode("Empty")
        if self.eat_p("*"):
            self.expect_name("as")
            specs.append(("*", self.binding_ident()))
        else:
            self.expect_p("{")
            while not self.is_p("}"):
                imported = self.module_name()
                local = self.binding_ident() if self.eat_name("as") else imported
                specs.append((imported, local))
                if not self.eat_p(","):
                    break
            self.expect_p("}")
        self.expect_name("from")
        source = self.module_source()
        self.semicolon()
        info["imports"].append((source, specs))
        return JSNode("Empty")

    def export_declaration(self):
        self.i += 1                                              # `export`
        info = self.module_info
        local = info["exports_local"]
        if self.eat_name("default"):
            t = self.tok
            nxt = self.peek()
            if t.v == "function" or (t.v == "async" and nxt.v == "function" and not nxt.nl):
                k = 2 if t.v == "async" else 1
                after = self.peek(k)
                if after.t == "punct" and after.v == "*":
                    after = self.peek(k + 1)
                if after.t == "name":                            # a named function declaration
                    node = self.function_declaration()
                    local["default"] = node.func.name
                    return node
            elif t.v == "class":
                if nxt.t == "name" and nxt.v != "extends":
                    node = self.class_declaration()
                    local["default"] = node.cls.name
                    return node
            expr = self.assignment()
            self.semicolon()
            local["default"] = "*default*"
            return JSNode("ExportDefaultExpr", expr=expr)
        if self.eat_p("*"):
            as_name = self.module_name() if self.eat_name("as") else None
            self.expect_name("from")
            source = self.module_source()
            self.semicolon()
            info["stars"].append((source, as_name))
            return JSNode("Empty")
        if self.eat_p("{"):
            specs = []
            while not self.is_p("}"):
                name = self.module_name()
                exported = self.module_name() if self.eat_name("as") else name
                specs.append((name, exported))
                if not self.eat_p(","):
                    break
            self.expect_p("}")
            if self.eat_name("from"):
                source = self.module_source()
                for name, exported in specs:
                    info["exports_from"].append((exported, source, name))
            else:
                for name, exported in specs:
                    local[exported] = name
            self.semicolon()
            return JSNode("Empty")
        v = self.tok.v
        if v in ("var", "const") or (v == "let" and self.let_is_declaration()):
            node = self.var_declaration(v)
            self.semicolon()
            for target, _init in node.decls:
                for name in _js_bound_names(target):
                    local[name] = name
            return node
        if v == "function" or (v == "async" and self.peek().v == "function"):
            node = self.function_declaration()
            local[node.func.name] = node.func.name
            return node
        if v == "class":
            node = self.class_declaration()
            local[node.cls.name] = node.cls.name
            return node
        self.error()

    def primary(self):
        t = self.tok
        tt = t.t
        if tt == "name" and t.v == "import":
            nxt = self.peek()
            if nxt.t == "punct" and nxt.v == "(":               # import("module")
                self.i += 2
                arg = self.assignment()
                if self.eat_p(",") and not self.is_p(")"):
                    self.assignment()
                    self.eat_p(",")
                self.expect_p(")")
                return JSNode("ImportCall", arg=arg)
            if nxt.t == "punct" and nxt.v == "." and self.peek(2).v == "meta":
                if not self.module:
                    self.error("Cannot use 'import.meta' outside a module")
                self.i += 3
                return JSNode("ImportMeta")
        if tt == "num":
            self.i += 1
            return JSNode("Num", value=t.v)
        if tt == "str":
            self.i += 1
            return JSNode("Str", value=t.v)
        if tt == "tmpl":
            self.i += 1
            return self.template_node(t)
        if tt == "regex":
            self.i += 1
            return JSNode("Regex", pattern=t.v[0], flags=t.v[1])
        if tt == "priv":
            # `#x in obj`
            self.i += 1
            return JSNode("Str", value=t.v)
        if tt == "name":
            v = t.v
            if v == "function":
                return self.function_expression()
            if v == "async" and self.peek().v == "function" and not self.peek().nl:
                return self.function_expression()
            if v == "class":
                return self.class_expression()
            if v == "this":
                self.i += 1
                self.fn.uses_this = True
                return JSNode("This")
            if v == "null":
                self.i += 1
                return JSNode("Null")
            if v == "true":
                self.i += 1
                return JSNode("Bool", value=True)
            if v == "false":
                self.i += 1
                return JSNode("Bool", value=False)
            if v in _JS_KEYWORDS and v not in ("new", "super"):
                self.error()
            self.i += 1
            if v == "arguments":
                self.fn.uses_args = True
            return JSNode("Ident", name=v)
        if tt == "punct":
            v = t.v
            if v == "(":
                self.i += 1
                old, self.no_in = self.no_in, False
                expr = self.expression()
                self.no_in = old
                self.expect_p(")")
                return JSNode("Paren", expr=expr)
            if v == "[":
                return self.array_literal()
            if v == "{":
                return self.object_literal()
        self.error()

    def function_expression(self):
        start = self.tok
        is_async = self.eat_name("async")
        self.i += 1
        is_gen = self.eat_p("*")
        name = None
        if self.tok.t == "name" and not self.is_p("("):
            name = self.binding_ident()
        return self.function_rest(name, is_async, is_gen, start)

    def array_literal(self):
        self.i += 1
        elements = []
        old, self.no_in = self.no_in, False
        while not self.is_p("]"):
            if self.is_p(","):
                self.i += 1
                elements.append(None)
                continue
            if self.eat_p("..."):
                elements.append(JSNode("Spread", arg=self.assignment()))
            else:
                elements.append(self.assignment())
            if not self.is_p("]"):
                self.expect_p(",")
        self.no_in = old
        self.i += 1
        return JSNode("Array", elements=elements)

    def object_literal(self):
        self.i += 1
        props = []
        old, self.no_in = self.no_in, False
        while not self.is_p("}"):
            start = self.tok
            if self.eat_p("..."):
                props.append(JSNode("Prop", kind="spread", key=None, computed=False, value=self.assignment(),
                                    shorthand=False, shorthand_default=None))
            else:
                props.append(self.object_property(start))
            if not self.is_p("}"):
                self.expect_p(",")
        self.no_in = old
        self.i += 1
        return JSNode("Object", props=props)

    def object_property(self, start):
        is_async = is_gen = False
        kind = "init"
        nxt = self.peek()
        plain_next = nxt.t == "punct" and nxt.v in (",", ":", "(", "}", "=")
        if self.is_name("async") and not plain_next and not nxt.nl:
            self.i += 1
            is_async = True
        if self.eat_p("*"):
            is_gen = True
        nxt = self.peek()
        plain_next = nxt.t == "punct" and nxt.v in (",", ":", "(", "}", "=")
        if (self.is_name("get") or self.is_name("set")) and not plain_next and not is_async and not is_gen:
            kind = self.next().v
        key, computed = self.property_key()
        if self.is_p("("):
            func = self.function_rest(key if isinstance(key, str) else None, is_async, is_gen, start, "method")
            return JSNode("Prop", kind="init" if kind == "init" else kind, key=key, computed=computed, value=func,
                          shorthand=False, shorthand_default=None, method=True)
        if kind != "init":
            self.error()
        if self.eat_p(":"):
            value = self.assignment()
            return JSNode("Prop", kind="init", key=key, computed=computed, value=value, shorthand=False,
                          shorthand_default=None)
        # shorthand {a} or {a = 1} (the latter only valid as a destructuring pattern)
        if computed or not isinstance(key, str) or key in _JS_KEYWORDS and key not in ("undefined",):
            self.error()
        if key == "arguments":
            self.fn.uses_args = True
        value = JSNode("Ident", name=key)
        default = None
        if self.eat_p("="):
            default = self.assignment()
        return JSNode("Prop", kind="init", key=key, computed=False, value=value, shorthand=True,
                      shorthand_default=default)


def _js_num_to_key(x):
    if x == int(x) and abs(x) < 1e21:
        return str(int(x))
    return _js_num_to_str(x)


def _js_num_to_str(x):
    """Number::toString(10)."""
    if x != x:
        return "NaN"
    if x == 0:
        return "0"
    if x in (float("inf"), float("-inf")):
        return "Infinity" if x > 0 else "-Infinity"
    sign = "-" if x < 0 else ""
    x = abs(x)
    r = repr(x)
    if "e" in r or "E" in r:
        mant, exp = r.lower().split("e")
        exp = int(exp)
    else:
        mant, exp = r, 0
    if "." in mant:
        ip, fp = mant.split(".")
    else:
        ip, fp = mant, ""
    if fp == "0":
        fp = ""
    digits = (ip + fp).lstrip("0")
    # decimal point position relative to the start of `digits`
    n = len(ip) + exp - (len(ip + fp) - len((ip + fp).lstrip("0")))
    digits = digits.rstrip("0") or "0"
    k = len(digits)
    if k <= n <= 21:
        return sign + digits + "0" * (n - k)
    if 0 < n <= 21:
        return sign + digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return sign + "0." + "0" * (-n) + digits
    e = n - 1
    es = ("+" if e >= 0 else "-") + str(abs(e))
    if k == 1:
        return sign + digits + "e" + es
    return sign + digits[0] + "." + digits[1:] + "e" + es


def _syntax_where(src, err):
    """'line 3, column 40: ...the text around it...' for a syntax error, so a failing script can be found."""
    pos = err.pos
    if pos is None or not (0 <= pos <= len(src)):
        return f"line {err.line}" if err.line else ""
    line = src.count("\n", 0, pos) + 1
    col = pos - (src.rfind("\n", 0, pos) + 1) + 1
    around = src[max(pos - 50, 0):pos].replace("\n", " ") + " <<HERE>> " + src[pos:pos + 40].replace("\n", " ")
    return f"line {line}, column {col}: ...{around}..."


def js_parse(src, **kw):
    try:
        return JSParser(src, **kw).parse_program()
    except JSSyntaxError as err:
        err.where = _syntax_where(src, err)
        raise


# ================================================================================ values & objects
class _JSUndefined:
    __slots__ = ()

    def __repr__(self):
        return "undefined"

    def __bool__(self):
        return False


UNDEF = _JSUndefined()


class _JSSentinel:
    def __init__(self, name):
        self.name = name

    def __repr__(self):
        return self.name


HOLE = _JSSentinel("<hole>")          # a missing array element
TDZ = _JSSentinel("<tdz>")            # a let/const/class binding that isn't initialised yet
UNINIT = _JSSentinel("<uninit>")      # `this` in a derived constructor before super()
MISSING = _JSSentinel("<missing>")


class JSSymbol:
    __slots__ = ("description",)

    def __init__(self, description=None):
        self.description = description

    def __repr__(self):
        return f"Symbol({self.description or ''})"


SYM_ITERATOR = JSSymbol("Symbol.iterator")
SYM_ASYNC_ITERATOR = JSSymbol("Symbol.asyncIterator")
SYM_HAS_INSTANCE = JSSymbol("Symbol.hasInstance")
SYM_TO_PRIMITIVE = JSSymbol("Symbol.toPrimitive")
SYM_TO_STRING_TAG = JSSymbol("Symbol.toStringTag")
SYM_UNSCOPABLES = JSSymbol("Symbol.unscopables")
SYM_SPECIES = JSSymbol("Symbol.species")


class JSThrow(Exception):
    """A JavaScript exception in flight; .value is the thrown JS value."""

    def __init__(self, value):
        super().__init__("JS exception")
        self.value = value


class _JSBreak(Exception):
    def __init__(self, label=None):
        self.label = label


class _JSContinue(Exception):
    def __init__(self, label=None):
        self.label = label


class _JSReturn(Exception):
    def __init__(self, value):
        self.value = value


class _JSShortCircuit(Exception):
    pass


class _JSGenReturn(Exception):
    def __init__(self, value):
        self.value = value


# property attribute flags
F_NONENUM, F_READONLY, F_NONCONFIG = 1, 2, 4
F_HIDDEN = F_NONENUM                     # methods and builtins: writable, configurable, not enumerable
F_FROZEN = F_NONENUM | F_READONLY | F_NONCONFIG


class JSAccessor:
    __slots__ = ("get", "set")

    def __init__(self, get=None, set=None):
        self.get, self.set = get, set


class JSObject:
    def __init__(self, proto=None, cls="Object"):
        self.props = {}
        self.proto = proto
        self.attrs = None                # key -> flags, only for keys that aren't plain
        self.cls = cls
        self.extensible = True

    # -- own property primitives (overridden by arrays, host objects ...) -----------------
    def get_own_prop(self, key):
        return self.props.get(key, MISSING)

    def has_own(self, key):
        return self.get_own_prop(key) is not MISSING

    def flags(self, key):
        return self.attrs.get(key, 0) if self.attrs else 0

    def set_own(self, key, value):
        """Create or overwrite an own data property (no setter / readonly checks)."""
        if key not in self.props and not self.extensible:
            return
        self.props[key] = value

    def define(self, key, value, flags=0):
        self.set_own(key, value)
        if flags:
            if self.attrs is None:
                self.attrs = {}
            self.attrs[key] = flags
        elif self.attrs and key in self.attrs:
            del self.attrs[key]

    def delete_own(self, key):
        if key in self.props:
            if self.flags(key) & F_NONCONFIG:
                return False
            del self.props[key]
            if self.attrs and key in self.attrs:
                del self.attrs[key]
        return True

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        keys = []
        ints, strs, syms = [], [], []
        for k in self.props:
            if self.attrs and enumerable_only and self.attrs.get(k, 0) & F_NONENUM:
                continue
            if k.__class__ is str:
                if strings:
                    if _js_array_index(k) >= 0:
                        ints.append(k)
                    else:
                        strs.append(k)
            elif symbols:
                syms.append(k)
        if ints:
            ints.sort(key=int)
        keys = ints + strs + syms
        return keys

    # -- property access ------------------------------------------------------------------
    def get(self, key, receiver=None):
        o = self
        while o is not None:
            v = o.get_own_prop(key)
            if v is not MISSING:
                if v.__class__ is JSAccessor:
                    if v.get is None:
                        return UNDEF
                    return v.get.call(self if receiver is None else receiver, [])
                return v
            o = o.proto
        return UNDEF

    def has(self, key):
        o = self
        while o is not None:
            if o.get_own_prop(key) is not MISSING:
                return True
            o = o.proto
        return False

    def put(self, key, value, receiver=None):
        o = self
        while o is not None:
            v = o.get_own_prop(key)
            if v is not MISSING:
                if v.__class__ is JSAccessor:
                    if v.set is not None:
                        v.set.call(self if receiver is None else receiver, [value])
                    return
                if o.flags(key) & F_READONLY:
                    return
                if o is self:
                    self.set_own(key, value)
                    return
                break
            o = o.proto
        target = self if receiver is None or not isinstance(receiver, JSObject) else receiver
        target.set_own(key, value)

    # -- misc -----------------------------------------------------------------------------------
    is_callable = False

    def __repr__(self):
        return f"<JSObject {self.cls}>"


def _js_array_index(k):
    """The array index a property-key string denotes, or -1."""
    if k.isdigit() and (k == "0" or k[0] != "0") and len(k) < 11:
        n = int(k)
        if n < 4294967295:
            return n
    return -1


class JSArray(JSObject):
    def __init__(self, items=None, proto=None):
        super().__init__(_R.ArrayProto if proto is None else proto, "Array")
        self.items = [] if items is None else items
        self.frozen = False

    def get_own_prop(self, key):
        if key.__class__ is str:
            if key == "length":
                return float(len(self.items))
            if key and key[0].isdigit():
                i = _js_array_index(key)
                if i >= 0:
                    if i < len(self.items):
                        v = self.items[i]
                        return MISSING if v is HOLE else v
                    return MISSING
        return self.props.get(key, MISSING)

    def flags(self, key):
        if key == "length":
            return F_NONENUM | F_NONCONFIG | (F_READONLY if self.frozen else 0)
        if self.frozen and key.__class__ is str and _js_array_index(key) >= 0:
            return F_READONLY | F_NONCONFIG
        return JSObject.flags(self, key)

    def set_own(self, key, value):
        if key.__class__ is str:
            if key == "length":
                if self.frozen:
                    return
                n = to_int(value)
                if n < len(self.items):
                    del self.items[n:]
                else:
                    self.items.extend([HOLE] * (n - len(self.items)))
                return
            i = _js_array_index(key)
            if i >= 0:
                if self.frozen or (not self.extensible and i >= len(self.items)):
                    return
                if i < len(self.items):
                    self.items[i] = value
                else:
                    if i - len(self.items) > 50_000_000:
                        throw_error("RangeError", "Invalid array length")
                    self.items.extend([HOLE] * (i - len(self.items)))
                    self.items.append(value)
                return
        JSObject.set_own(self, key, value)

    def delete_own(self, key):
        if key.__class__ is str:
            if key == "length":
                return False
            i = _js_array_index(key)
            if i >= 0:
                if self.frozen:
                    return False
                if i < len(self.items):
                    self.items[i] = HOLE
                return True
        return JSObject.delete_own(self, key)

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        keys = []
        if strings:
            keys = [str(i) for i, v in enumerate(self.items) if v is not HOLE]
            if not enumerable_only:
                keys.append("length")
        return keys + JSObject.own_keys(self, strings, symbols, enumerable_only)


class JSFunctionBase(JSObject):
    is_callable = True

    def __init__(self, proto=None):
        super().__init__(_R.FunctionProto if proto is None else proto, "Function")

    def call(self, this, args):
        raise NotImplementedError

    def construct(self, args, new_target=None):
        throw_error("TypeError", f"{self.get('name')} is not a constructor")


class JSNative(JSFunctionBase):
    def __init__(self, name, fn, length=0, ctor=None):
        super().__init__()
        self.fn = fn
        self.ctor = ctor                         # ctor(args, new_target) -> object, or None if not constructible
        self.define("name", name, F_NONENUM | F_READONLY)
        self.define("length", float(length), F_NONENUM | F_READONLY)
        self.instance_check = None

    def call(self, this, args):
        return self.fn(this, args)

    def construct(self, args, new_target=None):
        if self.ctor is None:
            throw_error("TypeError", f"{self.get('name')} is not a constructor")
        return self.ctor(args, self if new_target is None else new_target)


class JSBound(JSFunctionBase):
    def __init__(self, target, bound_this, bound_args):
        super().__init__()
        self.target, self.bound_this, self.bound_args = target, bound_this, bound_args
        name = target.get("name")
        self.define("name", "bound " + (name if isinstance(name, str) else ""), F_NONENUM | F_READONLY)
        self.define("length", max(0.0, to_number(target.get("length")) - len(bound_args)), F_NONENUM | F_READONLY)

    def call(self, this, args):
        return self.target.call(self.bound_this, self.bound_args + list(args))

    def construct(self, args, new_target=None):
        return self.target.construct(self.bound_args + list(args), self.target if new_target in (None, self) else new_target)


class JSBox(JSObject):
    """new Number(1) / new String("x") / new Boolean(true) / Object(Symbol())."""

    def __init__(self, value, proto, cls):
        super().__init__(proto, cls)
        self.value = value

    def get_own_prop(self, key):
        if self.cls == "String" and key.__class__ is str:
            if key == "length":
                return float(len(self.value))
            i = _js_array_index(key)
            if 0 <= i < len(self.value):
                return self.value[i]
        return self.props.get(key, MISSING)

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        keys = [str(i) for i in range(len(self.value))] if self.cls == "String" and strings else []
        return keys + JSObject.own_keys(self, strings, symbols, enumerable_only)


class JSHost(JSObject):
    """A Python object seen from JavaScript. Property access is routed to the host's bridge."""

    def __init__(self, target, bridge, proto=None):
        super().__init__(_R.ObjectProto if proto is None else proto, "Host")
        self.target, self.bridge = target, bridge

    def get_own_prop(self, key):
        v = self.props.get(key, MISSING)
        if v is not MISSING:
            return v
        return self.bridge.get(self, key)

    def get(self, key, receiver=None):
        v = self.get_own_prop(key)
        if v is MISSING:
            return self.proto.get(key, self) if self.proto is not None else UNDEF
        if v.__class__ is JSAccessor:
            return v.get.call(self, []) if v.get else UNDEF
        return v

    def put(self, key, value, receiver=None):
        if not self.bridge.put(self, key, value):
            JSObject.put(self, key, value)

    def set_own(self, key, value):
        if not self.bridge.put(self, key, value):
            JSObject.set_own(self, key, value)

    def delete_own(self, key):
        if self.bridge.delete(self, key):
            return True
        return JSObject.delete_own(self, key)

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        return self.bridge.keys(self) if strings else []


# ============================================================================= realm access
_R = None                                  # the realm (built-in prototypes and constructors), see _init_realm()


def throw_error(kind, message):
    raise JSThrow(make_error(kind, message))


def make_error(kind, message):
    proto = _R.error_protos.get(kind, _R.ErrorProto)
    err = JSObject(proto, "Error")
    err.define("message", message, F_HIDDEN)
    err.define("stack", f"{kind}: {message}\n    at <anonymous>", F_HIDDEN)
    return err


# ============================================================================= conversions
_JS_NUM_STR_RE = _jsre.compile(r"^[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?$")
_JS_WHITESPACE = " \t\n\r\f\v\u00a0\ufeff\u2028\u2029\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u202f\u205f\u3000"
_NUM_TYPES = (float, int)


class JSBigInt(int):
    """A JavaScript BigInt. A separate type so it can never be mistaken for the plain ints used as numbers."""
    __slots__ = ()

    def __repr__(self):
        return f"{int(self)}n"


def js_typeof(v):
    t = type(v)
    if t is str:
        return "string"
    if t is float or t is int:
        return "number"
    if t is JSBigInt:
        return "bigint"
    if t is bool:
        return "boolean"
    if v is UNDEF:
        return "undefined"
    if v is None:
        return "object"
    if t is JSSymbol:
        return "symbol"
    if isinstance(v, JSObject):
        return "function" if v.is_callable else "object"
    return "object"


def is_object(v):
    return isinstance(v, JSObject)


def is_nullish(v):
    return v is None or v is UNDEF


def to_boolean(v):
    t = type(v)
    if t is bool:
        return v
    if t is str:
        return v != ""
    if t is float or t is int:
        return v == v and v != 0
    if t is JSBigInt:
        return v != 0
    if v is None or v is UNDEF:
        return False
    return True


def str_to_number(s):
    s = s.strip(_JS_WHITESPACE)
    if s == "":
        return 0.0
    if _JS_NUM_STR_RE.match(s):
        return float(s)
    low = s.lower()
    try:
        if low.startswith("0x"):
            return float(int(s[2:], 16))
        if low.startswith("0o"):
            return float(int(s[2:], 8))
        if low.startswith("0b"):
            return float(int(s[2:], 2))
    except ValueError:
        return float("nan")
    if s in ("Infinity", "+Infinity"):
        return float("inf")
    if s == "-Infinity":
        return float("-inf")
    return float("nan")


def to_primitive(v, hint="default"):
    if not isinstance(v, JSObject):
        return v
    ex = v.get(SYM_TO_PRIMITIVE)
    if ex is not UNDEF and ex is not None:
        if not (isinstance(ex, JSObject) and ex.is_callable):
            throw_error("TypeError", "Symbol.toPrimitive is not a function")
        r = ex.call(v, [hint])
        if not isinstance(r, JSObject):
            return r
        throw_error("TypeError", "Cannot convert object to primitive value")
    order = ("toString", "valueOf") if hint == "string" or (hint == "default" and v.cls == "Date") else ("valueOf", "toString")
    for name in order:
        m = v.get(name)
        if isinstance(m, JSObject) and m.is_callable:
            r = m.call(v, [])
            if not isinstance(r, JSObject):
                return r
    throw_error("TypeError", "Cannot convert object to primitive value")


def to_number(v):
    t = type(v)
    if t is float:
        return v
    if t is int:
        return float(v)
    if t is bool:
        return 1.0 if v else 0.0
    if t is str:
        return str_to_number(v)
    if v is None:
        return 0.0
    if v is UNDEF:
        return float("nan")
    if t is JSSymbol:
        throw_error("TypeError", "Cannot convert a Symbol value to a number")
    if t is JSBigInt:
        throw_error("TypeError", "Cannot convert a BigInt value to a number")
    return to_number(to_primitive(v, "number"))


def to_string(v):
    t = type(v)
    if t is str:
        return v
    if t is float:
        return _js_num_to_str(v)
    if t is int:
        return str(v)
    if t is bool:
        return "true" if v else "false"
    if v is None:
        return "null"
    if v is UNDEF:
        return "undefined"
    if t is JSSymbol:
        throw_error("TypeError", "Cannot convert a Symbol value to a string")
    if t is JSBigInt:
        return str(int(v))
    return to_string(to_primitive(v, "string"))


def to_integer(v):
    n = to_number(v)
    if n != n:
        return 0
    if n in (float("inf"), float("-inf")):
        return n
    return int(n)


_INT_LIMIT = 2 ** 53
_MAX_STRING = 2 ** 29 - 24                     # the longest string V8 allows


def to_int(v):
    """ToIntegerOrInfinity as a Python int, for int() sites: NaN is 0, and the infinities become +-2**53 (bigger than any
    length), so int() is never handed a value it can't convert."""
    n = to_number(v)
    if n != n:
        return 0
    if n >= _INT_LIMIT:
        return _INT_LIMIT
    if n <= -_INT_LIMIT:
        return -_INT_LIMIT
    return int(n)


def to_int32(v):
    n = to_number(v)
    if n != n or n in (float("inf"), float("-inf")):
        return 0
    n = int(n) & 0xFFFFFFFF
    return n - 0x100000000 if n >= 0x80000000 else n


def to_uint32(v):
    n = to_number(v)
    if n != n or n in (float("inf"), float("-inf")):
        return 0
    return int(n) & 0xFFFFFFFF


def to_object(v):
    if isinstance(v, JSObject):
        return v
    t = type(v)
    if t is str:
        return JSBox(v, _R.StringProto, "String")
    if t is float or t is int:
        return JSBox(float(v), _R.NumberProto, "Number")
    if t is bool:
        return JSBox(v, _R.BooleanProto, "Boolean")
    if t is JSSymbol:
        return JSBox(v, _R.SymbolProto, "Symbol")
    throw_error("TypeError", "Cannot convert undefined or null to object")


def _js_num_key(x):
    if x == x and x not in (float("inf"), float("-inf")) and x == int(x):
        return str(int(x))
    return _js_num_to_str(x)


def to_key(v):
    t = type(v)
    if t is str:
        return v
    if t is float:
        return _js_num_key(v)
    if t is int or t is JSBigInt:
        return str(int(v))
    if t is JSSymbol:
        return v
    v = to_primitive(v, "string")
    if type(v) is JSSymbol:
        return v
    return to_string(v)


def strict_equals(a, b):
    ta, tb = type(a), type(b)
    if ta in _NUM_TYPES and tb in _NUM_TYPES:
        return a == b
    if ta is not tb:
        return False
    if ta is str or ta is bool or ta is JSBigInt:
        return a == b
    return a is b


def loose_equals(a, b):
    ta, tb = type(a), type(b)
    if ta is tb or (ta in _NUM_TYPES and tb in _NUM_TYPES):
        return strict_equals(a, b)
    if ta is JSBigInt or tb is JSBigInt:
        x, y = (a, b) if ta is JSBigInt else (b, a)
        if type(y) in _NUM_TYPES:
            return x == y
        if type(y) is str:
            parsed = _str_to_bigint(y)
            return parsed is not None and parsed == x
        if type(y) is bool:
            return x == (1 if y else 0)
        if isinstance(y, JSObject):
            return loose_equals(x, to_primitive(y))
        return False
    if (a is None or a is UNDEF) and (b is None or b is UNDEF):
        return True
    if a is None or a is UNDEF or b is None or b is UNDEF:
        return False
    if ta in _NUM_TYPES and tb is str:
        return a == str_to_number(b)
    if ta is str and tb in _NUM_TYPES:
        return str_to_number(a) == b
    if ta is bool:
        return loose_equals(1.0 if a else 0.0, b)
    if tb is bool:
        return loose_equals(a, 1.0 if b else 0.0)
    if isinstance(a, JSObject) and not isinstance(b, JSObject):
        return loose_equals(to_primitive(a), b)
    if isinstance(b, JSObject) and not isinstance(a, JSObject):
        return loose_equals(a, to_primitive(b))
    return False


def same_value_zero(a, b):
    if type(a) in _NUM_TYPES and type(b) in _NUM_TYPES:
        return a == b or (a != a and b != b)
    return strict_equals(a, b)


def same_value(a, b):
    if type(a) in _NUM_TYPES and type(b) in _NUM_TYPES:
        if a != a and b != b:
            return True
        if a == 0 and b == 0:
            return _jsmath.copysign(1, a) == _jsmath.copysign(1, b)
        return a == b
    return strict_equals(a, b)


def is_callable(v):
    return isinstance(v, JSObject) and v.is_callable


# ================================================================== property access on any value
def get_member(obj, key):
    if isinstance(obj, JSObject):
        return obj.get(key)
    t = type(obj)
    if t is str:
        if key.__class__ is str:
            if key == "length":
                return float(len(obj))
            if key.isdigit():
                i = _js_array_index(key)
                return obj[i] if 0 <= i < len(obj) else UNDEF
        return _R.StringProto.get(key, obj)
    if t is float or t is int:
        return _R.NumberProto.get(key, obj)
    if t is JSBigInt:
        return _R.BigIntProto.get(key, obj)
    if t is bool:
        return _R.BooleanProto.get(key, obj)
    if t is JSSymbol:
        return _R.SymbolProto.get(key, obj)
    shown = key if key.__class__ is str else (f"Symbol({key.description})" if isinstance(key, JSSymbol) else str(key))
    throw_error("TypeError", f"Cannot read properties of {'undefined' if obj is UNDEF else 'null'} (reading '{shown}')")


def set_member(obj, key, value):
    if isinstance(obj, JSObject):
        obj.put(key, value)
        return
    if obj is None or obj is UNDEF:
        shown = key if key.__class__ is str else str(key)
        throw_error("TypeError", f"Cannot set properties of {'undefined' if obj is UNDEF else 'null'} (setting '{shown}')")


def js_call(fn, this, args):
    if isinstance(fn, JSObject) and fn.is_callable:
        return fn.call(this, args)
    throw_error("TypeError", f"{js_describe(fn)} is not a function")


def js_describe(v):
    if isinstance(v, JSObject):
        return "#<Object>" if not v.is_callable else "function"
    if type(v) is str:
        return f'"{v}"'
    try:
        return to_string(v)
    except JSThrow:
        return "value"


def js_construct(fn, args):
    if isinstance(fn, JSObject) and fn.is_callable:
        return fn.construct(args, fn)
    throw_error("TypeError", f"{js_describe(fn)} is not a constructor")


def get_method(obj, key):
    m = get_member(obj, key)
    if m is UNDEF or m is None:
        return None
    if not is_callable(m):
        throw_error("TypeError", f"{js_describe(m)} is not a function")
    return m


# ============================================================================ iteration
def js_iterate(value):
    """Python generator over a JS iterable (arrays, strings, Map, Set, generators, custom iterators)."""
    if value.__class__ is JSArray and value.proto is _R.ArrayProto and _R.array_iter_pristine():
        items = value.items
        i = 0
        while i < len(items):
            v = items[i]
            yield UNDEF if v is HOLE else v
            i += 1
        return
    if type(value) is str:
        yield from value
        return
    method = None
    if value is not None and value is not UNDEF:
        method = get_member(value, SYM_ITERATOR)
    if not is_callable(method):
        throw_error("TypeError", f"{_js_expr_shown(value)} is not iterable")
    it = method.call(value, [])
    if not isinstance(it, JSObject):
        throw_error("TypeError", "Result of the Symbol.iterator method is not an object")
    nxt = it.get("next")
    done_normally = False
    try:
        while True:
            r = js_call(nxt, it, [])
            if not isinstance(r, JSObject):
                throw_error("TypeError", f"Iterator result {js_describe(r)} is not an object")
            if to_boolean(r.get("done")):
                done_normally = True
                return
            yield r.get("value")
    finally:
        if not done_normally:                  # the loop was left early: tell the iterator
            ret = it.get("return")
            if is_callable(ret):
                try:
                    ret.call(it, [])
                except JSThrow:
                    pass


def _js_expr_shown(v):
    if v is UNDEF:
        return "undefined"
    if v is None:
        return "null"
    if isinstance(v, JSObject):
        return "object"
    return to_string(v) if type(v) is not JSSymbol else "symbol"


def js_iter_result(value, done):
    o = JSObject(_R.ObjectProto)
    o.props["value"] = value
    o.props["done"] = done
    return o


def js_make_iterator(pygen, proto=None):
    """A JS iterator object driven by a Python generator."""
    it = JSObject(_R.IteratorProto if proto is None else proto, "Iterator")

    def nxt(this, args):
        try:
            return js_iter_result(next(pygen), False)
        except StopIteration:
            return js_iter_result(UNDEF, True)
    it.define("next", JSNative("next", nxt, 0), F_HIDDEN)
    return it


# =============================================================================== scopes
class _WithVars:
    """The variables of a `with (obj)` scope: a live view of the object's properties."""
    __slots__ = ("obj",)

    def __init__(self, obj):
        self.obj = obj

    def get(self, name, default=None):
        o = self.obj
        if o.has(name):
            un = o.get(SYM_UNSCOPABLES) if SYM_UNSCOPABLES is not None else UNDEF
            if not (isinstance(un, JSObject) and to_boolean(un.get(name))):
                return o.get(name)
        return default

    def __contains__(self, name):
        return self.get(name, MISSING) is not MISSING

    def __getitem__(self, name):
        v = self.get(name, MISSING)
        if v is MISSING:
            raise KeyError(name)
        return v

    def __setitem__(self, name, value):
        self.obj.put(name, value)


class JSScope:
    __slots__ = ("vars", "parent", "consts", "fn", "this", "has_this", "args", "new_target", "gobj")

    def __init__(self, parent=None):
        self.vars = {}
        self.parent = parent
        self.consts = None
        self.fn = None
        self.this = UNDEF
        self.has_this = False
        self.args = None
        self.new_target = UNDEF
        self.gobj = None


# ============================================================================= coroutines
_JS_TL = _jsthreading.local()
try:
    _jsthreading.stack_size(64 * 1024 * 1024)
except (ValueError, RuntimeError):
    pass


class JSCoroutine:
    """Runs `body()` on its own thread, handing control back and forth, so generators and async
    functions can be suspended in the middle of the tree-walking evaluator."""

    def __init__(self, body):
        self.body = body
        self.thread = None
        self.resume_sem = _jsthreading.Semaphore(0)
        self.yield_sem = _jsthreading.Semaphore(0)
        self.out = None
        self.inbox = None
        self.done = False
        self.running = False

    def resume(self, mode, value):
        if self.done:
            if mode == "throw":
                raise JSThrow(value)
            return ("return", value if mode == "return" else UNDEF)
        if self.running:
            throw_error("TypeError", "Generator is already running")
        self.inbox = (mode, value)
        if self.thread is None:
            if mode == "throw":
                self.done = True
                raise JSThrow(value)
            if mode == "return":
                self.done = True
                return ("return", value)
            self.thread = _jsthreading.Thread(target=self._run, daemon=True)
            self.running = True
            self.thread.start()
        else:
            self.running = True
            self.resume_sem.release()
        saved_depth = _JS_DEPTH[0]
        self.yield_sem.acquire()
        _JS_DEPTH[0] = saved_depth
        self.running = False
        out = self.out
        if out[0] == "throw":
            self.done = True
            raise out[1]
        if out[0] == "return":
            self.done = True
        return out

    def _run(self):
        _JS_TL.coro = self
        _JS_DEPTH[0] = 0
        try:
            self.out = ("return", self.body())
        except _JSGenReturn as r:
            self.out = ("return", r.value)
        except BaseException as e:
            self.out = ("throw", e)
        self.yield_sem.release()

    def suspend(self, kind, value):
        self.out = (kind, value)
        mine = _JS_DEPTH[0]
        self.yield_sem.release()
        self.resume_sem.acquire()
        _JS_DEPTH[0] = mine
        mode, v = self.inbox
        if mode == "throw":
            raise JSThrow(v)
        if mode == "return":
            raise _JSGenReturn(v)
        return v


def js_current_coroutine():
    return getattr(_JS_TL, "coro", None)


# ====================================================================================== operators
_INF = float("inf")
_NAN = float("nan")


def js_add(a, b):
    ta, tb = type(a), type(b)
    if ta is float and tb is float:
        return a + b
    if ta is str and tb is str:
        return a + b
    a, b = to_primitive(a), to_primitive(b)
    if type(a) is str or type(b) is str:
        return to_string(a) + to_string(b)
    if type(a) is JSBigInt or type(b) is JSBigInt:
        if type(a) is not type(b):
            _mix_error()
        return JSBigInt(a + b)
    return to_number(a) + to_number(b)


def js_div(a, b):
    a, b, big = _numeric_pair(a, b)
    if big:
        if b == 0:
            throw_error("RangeError", "Division by zero")
        q = abs(int(a)) // abs(int(b))
        return JSBigInt(q if (a < 0) == (b < 0) else -q)
    try:
        return a / b
    except ZeroDivisionError:
        if a == 0 or a != a:
            return _NAN
        neg = (a < 0) != (_jsmath.copysign(1.0, b) < 0)
        return -_INF if neg else _INF


def js_mod(a, b):
    a, b, big = _numeric_pair(a, b)
    if big:
        if b == 0:
            throw_error("RangeError", "Division by zero")
        r = abs(int(a)) % abs(int(b))
        return JSBigInt(-r if a < 0 else r)
    if b == 0 or a != a or b != b or a in (_INF, -_INF):
        return _NAN
    if b in (_INF, -_INF):
        return a
    r = _jsmath.fmod(a, b)
    return r if r != 0 else (-0.0 if a < 0 else 0.0)


def js_pow(a, b):
    a, b, big = _numeric_pair(a, b)
    if big:
        if b < 0:
            throw_error("RangeError", "Exponent must be non-negative")
        if b > 1_000_000 and abs(a) > 1:
            throw_error("RangeError", "Maximum BigInt size exceeded")
        return JSBigInt(int(a) ** int(b))
    if b == 0:
        return 1.0
    if a != a or b != b:
        return _NAN
    if b in (_INF, -_INF) and abs(a) == 1:
        return _NAN
    try:
        r = _jsmath.pow(a, b)
        return r
    except OverflowError:
        return -_INF if a < 0 and b == int(b) and int(b) % 2 else _INF
    except ValueError:
        if a == 0:
            return _INF
        return _NAN


def js_rel(op, a, b):
    ta, tb = type(a), type(b)
    if not (ta is float and tb is float):
        a, b = to_primitive(a, "number"), to_primitive(b, "number")
        if type(a) is str and type(b) is str:
            pass
        elif type(a) is JSBigInt or type(b) is JSBigInt:
            pair = []
            for x in (a, b):
                if type(x) is str:
                    x = _str_to_bigint(x)
                    if x is None:
                        return False
                pair.append(int(x) if type(x) is JSBigInt else to_number(x))
            a, b = pair
        else:
            a, b = to_number(a), to_number(b)
    if op == "<":
        return a < b
    if op == ">":
        return a > b
    if op == "<=":
        return a <= b
    return a >= b


def js_instanceof(v, ctor):
    if not isinstance(ctor, JSObject):
        throw_error("TypeError", "Right-hand side of 'instanceof' is not an object")
    h = ctor.get(SYM_HAS_INSTANCE)
    if is_callable(h) and h is not _R.default_has_instance:
        return to_boolean(h.call(ctor, [v]))
    if getattr(ctor, "instance_check", None) is not None:
        return ctor.instance_check(v)
    if not ctor.is_callable:
        throw_error("TypeError", "Right-hand side of 'instanceof' is not callable")
    while isinstance(ctor, JSBound):
        ctor = ctor.target
    if not isinstance(v, JSObject):
        return False
    proto = ctor.get("prototype")
    if not isinstance(proto, JSObject):
        throw_error("TypeError", "Function has non-object prototype 'undefined' in instanceof check")
    o = v.proto
    while o is not None:
        if o is proto:
            return True
        o = o.proto
    return False


def js_in(key, obj):
    if not isinstance(obj, JSObject):
        throw_error("TypeError", f"Cannot use 'in' operator to search for '{to_string(key) if type(key) is not JSSymbol else 'symbol'}' in {_js_expr_shown(obj) if not isinstance(obj, str) else obj}")
    return obj.has(to_key(key))


# ============================================================================== BigInt
def _str_to_bigint(s):
    s = s.strip(_JS_WHITESPACE)
    if s == "":
        return JSBigInt(0)
    try:
        low = s.lower()
        if low.startswith("0x"):
            return JSBigInt(int(s[2:], 16))
        if low.startswith("0o"):
            return JSBigInt(int(s[2:], 8))
        if low.startswith("0b"):
            return JSBigInt(int(s[2:], 2))
        if _jsre.fullmatch(r"[+-]?\d+", s):
            return JSBigInt(int(s))
    except ValueError:
        pass
    return None


def js_to_bigint(v):
    v = to_primitive(v, "number")
    t = type(v)
    if t is JSBigInt:
        return v
    if t is bool:
        return JSBigInt(1 if v else 0)
    if t is str:
        r = _str_to_bigint(v)
        if r is None:
            throw_error("SyntaxError", f"Cannot convert {v} to a BigInt")
        return r
    if t is float or t is int:
        if v != v or v in (_INF, -_INF) or v != int(v):
            throw_error("RangeError", f"The number {_js_num_to_str(float(v))} cannot be converted to a BigInt because it is not an integer")
        return JSBigInt(int(v))
    throw_error("TypeError", f"Cannot convert {to_string(v) if t is not JSSymbol else 'a Symbol'} to a BigInt")


def to_numeric(v):
    """The number or BigInt an arithmetic operator works on."""
    p = to_primitive(v, "number")
    return p if type(p) is JSBigInt else to_number(p)


def _mix_error():
    throw_error("TypeError", "Cannot mix BigInt and other types, use explicit conversions")


def _numeric_pair(a, b):
    a, b = to_numeric(a), to_numeric(b)
    ba, bb = type(a) is JSBigInt, type(b) is JSBigInt
    if ba != bb:
        _mix_error()
    return a, b, ba


def js_sub(a, b):
    a, b, big = _numeric_pair(a, b)
    return JSBigInt(a - b) if big else a - b


def js_mul(a, b):
    a, b, big = _numeric_pair(a, b)
    return JSBigInt(a * b) if big else a * b


def _big_binary(op):
    def f(a, b):
        a, b = to_numeric(a), to_numeric(b)
        ba, bb = type(a) is JSBigInt, type(b) is JSBigInt
        if ba or bb:
            if ba != bb:
                _mix_error()
            if op == ">>>":
                throw_error("TypeError", "BigInts have no unsigned right shift, use >> instead")
            a, b = int(a), int(b)
            if op in ("<<", ">>"):
                shift = b if op == "<<" else -b
                if shift > 10_000_000:
                    throw_error("RangeError", "Maximum BigInt size exceeded")
                return JSBigInt(a << shift if shift >= 0 else a >> -shift)
            return JSBigInt({"&": a & b, "|": a | b, "^": a ^ b}[op])
        if op == "&":
            return float(to_int32(a) & to_int32(b))
        if op == "|":
            return float(to_int32(a) | to_int32(b))
        if op == "^":
            return float(to_int32(a) ^ to_int32(b))
        if op == "<<":
            return float(to_int32(to_int32(a) << (to_uint32(b) & 31)))
        if op == ">>":
            return float(to_int32(a) >> (to_uint32(b) & 31))
        return float(to_uint32(a) >> (to_uint32(b) & 31))
    return f


_JS_BIN = {
    "+": js_add,
    "-": js_sub,
    "*": js_mul,
    "/": js_div,
    "%": js_mod,
    "**": js_pow,
    "==": loose_equals,
    "!=": lambda a, b: not loose_equals(a, b),
    "===": strict_equals,
    "!==": lambda a, b: not strict_equals(a, b),
    "<": lambda a, b: js_rel("<", a, b),
    ">": lambda a, b: js_rel(">", a, b),
    "<=": lambda a, b: js_rel("<=", a, b),
    ">=": lambda a, b: js_rel(">=", a, b),
    "&": _big_binary("&"),
    "|": _big_binary("|"),
    "^": _big_binary("^"),
    "<<": _big_binary("<<"),
    ">>": _big_binary(">>"),
    ">>>": _big_binary(">>>"),
    "instanceof": js_instanceof,
    "in": js_in,
}


def _js_expr_text(node):
    t = node.type
    if t == "Ident":
        return node.name
    if t == "This":
        return "this"
    if t == "Paren":
        return _js_expr_text(node.expr)
    if t == "Member":
        base = _js_expr_text(node.obj)
        if node.computed:
            p = node.prop
            if p.type == "Str":
                return f"{base}.{p.value}"
            if p.type == "Num":
                return f"{base}[{_js_num_to_str(p.value)}]"
            return f"{base}[...]"
        return f"{base}.{node.prop}"
    if t == "Call":
        return _js_expr_text(node.callee) + "(...)"
    if t == "Super":
        return "super"
    if t == "Chain":
        return _js_expr_text(node.expr)
    return "(intermediate value)"


# =================================================================================== scope helpers
def js_lookup(scope, name):
    s = scope
    last = scope
    while s is not None:
        v = s.vars.get(name, MISSING)
        if v is not MISSING:
            if v is TDZ:
                throw_error("ReferenceError", f"Cannot access '{name}' before initialization")
            return v
        last = s
        s = s.parent
    g = last.gobj
    if g is not None and g.has(name):
        return g.get(name)
    throw_error("ReferenceError", f"{name} is not defined")


def js_assign(scope, name, value):
    s = scope
    last = scope
    while s is not None:
        vars = s.vars
        if name in vars:
            if vars[name] is TDZ:
                throw_error("ReferenceError", f"Cannot access '{name}' before initialization")
            if s.consts is not None and name in s.consts:
                throw_error("TypeError", "Assignment to constant variable.")
            vars[name] = value
            return
        last = s
        s = s.parent
    last.gobj.put(name, value)


def js_get_this(scope):
    s = scope
    while s is not None:
        if s.has_this:
            v = s.this
            if v is UNINIT:
                throw_error("ReferenceError", "Must call super constructor in derived class before accessing 'this' or returning from derived constructor")
            return v
        s = s.parent
    return UNDEF


def _js_this_scope(scope):
    s = scope
    while s is not None:
        if s.has_this:
            return s
        s = s.parent
    return None


_JS_DEPTH = [0]
_JS_MAX_DEPTH = [600]


class JSBudgetExceeded(BaseException):
    """A page's scripts ran for longer than they are allowed to. (BaseException: JavaScript's try/catch can't swallow it.)"""


_JS_DEADLINE = [None]           # time.monotonic() value after which running scripts are stopped; None = no limit
_JS_TICKS = [4096]              # statements left until the clock is looked at again


def _js_budget_check():
    _JS_TICKS[0] = 4096
    deadline = _JS_DEADLINE[0]
    if deadline is not None and _jstime.monotonic() > deadline:
        _JS_DEADLINE[0] = None                      # raise once; the handler decides what happens next
        raise JSBudgetExceeded("script time budget used up")


class js_time_budget:
    """with js_time_budget(seconds): ...  stops any JavaScript still running after that many seconds.
    Nested budgets: the inner one can only shorten the outer one."""

    def __init__(self, seconds):
        self.seconds = seconds

    def __enter__(self):
        self.saved = _JS_DEADLINE[0]
        if self.seconds is not None:
            new = _jstime.monotonic() + self.seconds
            _JS_DEADLINE[0] = new if self.saved is None else min(new, self.saved)
        return self

    def __exit__(self, *exc):
        _JS_DEADLINE[0] = self.saved
        return False


# ================================================================================== functions
class JSFunction(JSFunctionBase):
    def __init__(self, node, scope, home=None):
        super().__init__()
        self.node, self.scope, self.home = node, scope, home
        self.is_class_ctor = False
        self.is_derived = False
        self.fields = []
        self.default_ctor = False
        n = 0
        for p in node.params:
            if p.type in ("AssignPattern", "RestElement"):
                break
            n += 1
        self.define("name", node.name or "", F_NONENUM | F_READONLY)
        self.define("length", float(n), F_NONENUM | F_READONLY)

    def get_own_prop(self, key):
        v = self.props.get(key, MISSING)
        if v is MISSING and key == "prototype":
            node = self.node
            if node.kind in ("function", "constructor") and not node.is_arrow and not node.is_async or node.is_gen:
                proto = JSObject(_R.GeneratorProto if node.is_gen else _R.ObjectProto)
                if not node.is_gen:
                    proto.define("constructor", self, F_HIDDEN)
                self.define("prototype", proto, F_NONENUM | F_NONCONFIG)
                return proto
        return v

    def call(self, this, args):
        return _EV.call_function(self, this, args)

    def construct(self, args, new_target=None):
        return _EV.construct_function(self, args, self if new_target is None else new_target)

    def source_text(self):
        return self.node.src


class JSGenerator(JSObject):
    def __init__(self, proto, coro):
        super().__init__(proto, "Generator")
        self.coro = coro


_UNI_MAX = 0x30000                                # properties are computed over the first three planes; that covers every living script and emoji
_UNI_CACHE = {}
_GC_LONG = {"letter": "L", "uppercase_letter": "Lu", "lowercase_letter": "Ll", "titlecase_letter": "Lt", "modifier_letter": "Lm",
            "other_letter": "Lo", "cased_letter": "LC", "mark": "M", "combining_mark": "M", "nonspacing_mark": "Mn", "spacing_mark": "Mc",
            "enclosing_mark": "Me", "number": "N", "decimal_number": "Nd", "letter_number": "Nl", "other_number": "No", "punctuation": "P",
            "connector_punctuation": "Pc", "dash_punctuation": "Pd", "open_punctuation": "Ps", "close_punctuation": "Pe",
            "initial_punctuation": "Pi", "final_punctuation": "Pf", "other_punctuation": "Po", "symbol": "S", "math_symbol": "Sm",
            "currency_symbol": "Sc", "modifier_symbol": "Sk", "other_symbol": "So", "separator": "Z", "space_separator": "Zs",
            "line_separator": "Zl", "paragraph_separator": "Zp", "other": "C", "control": "Cc", "format": "Cf", "private_use": "Co",
            "surrogate": "Cs", "unassigned": "Cn", "digit": "Nd", "punct": "P", "cntrl": "Cc"}
_SCRIPT_NAMES = {"latin": "LATIN", "latn": "LATIN", "greek": "GREEK", "grek": "GREEK", "cyrillic": "CYRILLIC", "cyrl": "CYRILLIC",
                 "han": "CJK", "hani": "CJK", "hiragana": "HIRAGANA", "hira": "HIRAGANA", "katakana": "KATAKANA", "kana": "KATAKANA",
                 "hangul": "HANGUL", "hang": "HANGUL", "arabic": "ARABIC", "arab": "ARABIC", "hebrew": "HEBREW", "hebr": "HEBREW",
                 "thai": "THAI", "devanagari": "DEVANAGARI", "deva": "DEVANAGARI", "armenian": "ARMENIAN", "georgian": "GEORGIAN",
                 "bengali": "BENGALI", "tamil": "TAMIL"}
_EMOJI_RANGES = [(0x23, 0x23), (0x2A, 0x2A), (0x30, 0x39), (0xA9, 0xA9), (0xAE, 0xAE), (0x203C, 0x203C), (0x2049, 0x2049), (0x2122, 0x2122),
                 (0x2139, 0x2139), (0x2194, 0x21AA), (0x231A, 0x23FF), (0x24C2, 0x24C2), (0x25AA, 0x25FE), (0x2600, 0x27BF),
                 (0x2934, 0x2935), (0x2B05, 0x2B55), (0x3030, 0x3030), (0x303D, 0x303D), (0x3297, 0x3299), (0x1F000, 0x1FAFF)]


def _prop_test(name, value):
    """A predicate on a code point for \\p{name} / \\p{name=value}, or None if the property is unknown."""
    import unicodedata as ud
    key = name.lower()
    if value is None:
        value, name_l = name, ""
        low = value.lower()
        gc = _GC_LONG.get(low) or (value if value[:1] in "LMNPSZC" and len(value) <= 2 else None)
        if gc:
            if gc == "LC":
                return lambda c: ud.category(chr(c)) in ("Lu", "Ll", "Lt")
            return lambda c, gc=gc: ud.category(chr(c)).startswith(gc)
        simple = {"any": lambda c: True, "ascii": lambda c: c < 128, "alphabetic": lambda c: chr(c).isalpha() or ud.category(chr(c)) == "Nl",
                  "alpha": lambda c: chr(c).isalpha(), "uppercase": lambda c: chr(c).isupper(), "lowercase": lambda c: chr(c).islower(),
                  "white_space": lambda c: chr(c).isspace(), "space": lambda c: chr(c).isspace(),
                  "ascii_hex_digit": lambda c: chr(c) in "0123456789abcdefABCDEF" if c < 128 else False,
                  "hex_digit": lambda c: chr(c) in "0123456789abcdefABCDEF" if c < 128 else False,
                  "id_start": lambda c: chr(c).isidentifier(), "id_continue": lambda c: ("a" + chr(c)).isidentifier(),
                  "emoji": lambda c: any(lo <= c <= hi for lo, hi in _EMOJI_RANGES) and c not in range(0x30, 0x3A) or c in (0x23, 0x2A) or 0x30 <= c <= 0x39,
                  "emoji_presentation": lambda c: 0x1F300 <= c <= 0x1FAFF or 0x2600 <= c <= 0x27BF and ud.category(chr(c)) == "So",
                  "extended_pictographic": lambda c: any(lo <= c <= hi for lo, hi in _EMOJI_RANGES) and not (0x30 <= c <= 0x39 or c in (0x23, 0x2A)),
                  "math": lambda c: ud.category(chr(c)) == "Sm", "dash": lambda c: ud.category(chr(c)) == "Pd",
                  "assigned": lambda c: ud.category(chr(c)) != "Cn"}
        return simple.get(low)
    key, low = key, value.lower()
    if key in ("general_category", "gc"):
        return _prop_test(value, None)
    if key in ("script", "sc", "script_extensions", "scx"):
        prefix = _SCRIPT_NAMES.get(low)
        if prefix is None:
            return None
        return lambda c, p=prefix: ud.name(chr(c), "").startswith(p)
    return None


def _unicode_property_class(spec, negate, in_class):
    name, _, value = spec.partition("=")
    test = _prop_test(name.strip(), value.strip() or None) if "=" in spec else _prop_test(spec.strip(), None)
    if test is None:
        raise JSSyntaxError(f"Invalid regular expression: Invalid property name in character class: {spec}")
    if spec not in _UNI_CACHE:
        ranges, start = [], None
        for c in range(_UNI_MAX):
            try:
                ok = bool(test(c))
            except (ValueError, TypeError):
                ok = False
            if ok and start is None:
                start = c
            elif not ok and start is not None:
                ranges.append((start, c - 1))
                start = None
        if start is not None:
            ranges.append((start, _UNI_MAX - 1))
        _UNI_CACHE[spec] = ranges
    ranges = _UNI_CACHE[spec]
    if negate:
        inv, prev = [], 0
        for lo, hi in ranges:
            if lo > prev:
                inv.append((prev, lo - 1))
            prev = hi + 1
        inv.append((prev, 0x10FFFF))
        ranges = inv
    body = "".join(("\\U%08x" % lo) if lo == hi else ("\\U%08x-\\U%08x" % (lo, hi)) for lo, hi in ranges)
    return body if in_class else ("[" + body + "]" if body else "(?!)")


def _js_make_arguments(args):
    a = JSArray(list(args), _R.ObjectProto)
    a.cls = "Arguments"
    a.define(SYM_ITERATOR, _R.ArrayProto.get("values"), F_HIDDEN)
    return a


def _js_for_in_keys(obj):
    if obj is None or obj is UNDEF:
        return []
    if type(obj) is str:
        return [str(i) for i in range(len(obj))]
    if not isinstance(obj, JSObject):
        return []
    seen, out = set(), []
    o = obj
    while o is not None:
        for k in o.own_keys(True, False, enumerable_only=False):
            if k in seen:
                continue
            seen.add(k)
            if not (o.flags(k) & F_NONENUM):
                out.append(k)
        o = o.proto
    return out


# ===================================================================================== evaluator
class _JSEval:
    def __init__(self):
        self.last = UNDEF
        E = {}
        for name in dir(self):
            if name.startswith("ev_"):
                E[name[3:]] = getattr(self, name)
        self.E = E
        S = {}
        for name in dir(self):
            if name.startswith("ex_"):
                S[name[3:]] = getattr(self, name)
        self.S = S

    # -- entry points --------------------------------------------------------------------------
    def run_program(self, prog, scope):
        gobj = scope.gobj
        for name in prog.vars:
            if not gobj.has_own(name):
                gobj.define(name, UNDEF)
        for name, kind in prog.lex:
            scope.vars[name] = TDZ
            if kind == "const":
                if scope.consts is None:
                    scope.consts = set()
                scope.consts.add(name)
        for f in prog.funcs:
            gobj.define(f.name, self.make_function(f, scope))
        self.last = UNDEF
        for st in prog.body:
            self.exec(st, scope)
        return self.last

    def ev(self, node, scope):
        return self.E[node.type](node, scope)

    def exec(self, node, scope):
        t = _JS_TICKS
        t[0] -= 1
        if t[0] <= 0:
            _js_budget_check()
        return self.S[node.type](node, scope)

    def make_function(self, node, scope, home=None):
        return JSFunction(node, scope, home)

    # -- function calls ---------------------------------------------------------------------------
    def _prepare(self, fn, this, args, new_target):
        node = fn.node
        scope = JSScope(fn.scope)
        scope.fn = fn
        vars = scope.vars
        if not node.is_arrow:
            scope.has_this = True
            if (this is UNDEF or this is None) and not node.strict and node.kind == "function" and new_target is None:
                this = fn.scope_global() if hasattr(fn, "scope_global") else self._global_of(fn.scope)
            scope.this = this
            scope.args = args
            scope.new_target = UNDEF if new_target is None else new_target
            if node.uses_args:
                vars["arguments"] = _js_make_arguments(args)
                if not node.strict:
                    vars["arguments"].define("callee", fn, F_HIDDEN)
        n = len(args)
        i = 0
        for p in node.params:
            pt = p.type
            if pt == "Ident":
                vars[p.name] = args[i] if i < n else UNDEF
            elif pt == "RestElement":
                self.bind(p.target, JSArray(list(args[i:])), scope, "param")
            else:
                self.bind(p, args[i] if i < n else UNDEF, scope, "param")
            i += 1
        return scope

    def _global_of(self, scope):
        s = scope
        while s.parent is not None:
            s = s.parent
        return s.gobj if s.gobj is not None else UNDEF

    def call_function(self, fn, this, args, new_target=None):
        node = fn.node
        if fn.is_class_ctor and new_target is None:
            throw_error("TypeError", f"Class constructor {fn.get('name')} cannot be invoked without 'new'")
        if node.is_gen:
            scope = self._prepare(fn, this, args, new_target)
            proto = fn.get("prototype")
            coro = JSCoroutine(lambda: self.run_body(node, scope))
            return JSGenerator(proto if isinstance(proto, JSObject) else _R.GeneratorProto, coro)
        if node.is_async:
            scope = self._prepare(fn, this, args, new_target)
            return js_async_start(lambda: self.run_body(node, scope))
        d = _JS_DEPTH
        if d[0] > _JS_MAX_DEPTH[0]:
            throw_error("RangeError", "Maximum call stack size exceeded")
        t = _JS_TICKS
        t[0] -= 1
        if t[0] <= 0:
            _js_budget_check()
        d[0] += 1
        try:
            scope = self._prepare(fn, this, args, new_target)
            return self.run_body(node, scope)
        finally:
            d[0] -= 1

    def run_body(self, node, scope):
        vars = scope.vars
        for name in node.vars:
            if name not in vars:
                vars[name] = UNDEF
        if node.lex:
            for name, kind in node.lex:
                vars[name] = TDZ
                if kind == "const":
                    if scope.consts is None:
                        scope.consts = set()
                    scope.consts.add(name)
        for f in node.funcs:
            vars[f.name] = JSFunction(f, scope)
        if node.expr_body:
            return self.ev(node.body, scope)
        try:
            for st in node.body:
                self.exec(st, scope)
        except _JSReturn as r:
            return r.value
        return UNDEF

    def construct_function(self, fn, args, new_target):
        node = fn.node
        if node.is_arrow or node.is_gen or node.is_async or node.kind in ("method", "field"):
            throw_error("TypeError", f"{fn.get('name') or 'anonymous'} is not a constructor")
        d = _JS_DEPTH
        if d[0] > _JS_MAX_DEPTH[0]:
            throw_error("RangeError", "Maximum call stack size exceeded")
        d[0] += 1
        try:
            if fn.is_derived:
                if fn.default_ctor:
                    parent = fn.proto
                    if not (isinstance(parent, JSObject) and parent.is_callable):
                        throw_error("TypeError", "Super constructor is not a constructor")
                    obj = parent.construct(args, new_target)
                    self.init_fields(fn, obj)
                    return obj
                scope = self._prepare(fn, UNINIT, args, new_target)
                result = self.run_body(node, scope)
                if isinstance(result, JSObject):
                    return result
                return js_get_this(scope)
            proto = new_target.get("prototype")
            obj = JSObject(proto if isinstance(proto, JSObject) else _R.ObjectProto)
            if fn.fields:
                self.init_fields(fn, obj)
            scope = self._prepare(fn, obj, args, new_target)
            result = self.run_body(node, scope)
            return result if isinstance(result, JSObject) else obj
        finally:
            d[0] -= 1

    def init_fields(self, fn, obj):
        for key, init in fn.fields:
            value = init.call(obj, []) if init is not None else UNDEF
            if init is not None and isinstance(value, JSFunction) and not value.get("name") and key.__class__ is str:
                value.define("name", key, F_NONENUM | F_READONLY)
            obj.define(key, value, F_NONENUM if key.__class__ is str and key.startswith("#") else 0)

    # -- statements ------------------------------------------------------------------------------------
    def ex_ExprStmt(self, node, scope):
        self.last = self.E[node.expr.type](node.expr, scope)

    def ex_Empty(self, node, scope):
        pass

    def ex_FuncDecl(self, node, scope):
        pass

    def ex_ClassDecl(self, node, scope):
        cls = self.eval_class(node.cls, scope)
        scope.vars[node.cls.name] = cls

    def ex_VarDecl(self, node, scope):
        kind = node.kind
        for target, init in node.decls:
            if init is None:
                if kind == "var":
                    continue
                if kind == "const":
                    throw_error("SyntaxError", "Missing initializer in const declaration")
                value = UNDEF
            else:
                value = self.E[init.type](init, scope)
                if target.type == "Ident":
                    value = self.name_anonymous(value, init, target.name)
            self.bind(target, value, scope, kind)

    def name_anonymous(self, value, node, name):
        if node.type in ("Func", "Class") and isinstance(value, JSFunction) and node.name is None:
            if not value.props.get("name"):
                value.define("name", name, F_NONENUM | F_READONLY)
        return value

    def ex_Return(self, node, scope):
        raise _JSReturn(UNDEF if node.arg is None else self.E[node.arg.type](node.arg, scope))

    def ex_Break(self, node, scope):
        raise _JSBreak(node.label)

    def ex_Continue(self, node, scope):
        raise _JSContinue(node.label)

    def ex_Throw(self, node, scope):
        raise JSThrow(self.ev(node.arg, scope))

    def ex_Block(self, node, scope):
        if node.lex or node.funcs:
            scope = JSScope(scope)
            self.declare_block(node, scope)
        S = self.S
        for st in node.body:
            S[st.type](st, scope)

    def declare_block(self, node, scope):
        for name, kind in node.lex:
            scope.vars[name] = TDZ
            if kind == "const":
                if scope.consts is None:
                    scope.consts = set()
                scope.consts.add(name)
        for f in node.funcs:
            scope.vars[f.name] = JSFunction(f, scope)

    def ex_If(self, node, scope):
        if to_boolean(self.ev(node.test, scope)):
            self.exec(node.cons, scope)
        elif node.alt is not None:
            self.exec(node.alt, scope)

    def ex_Labeled(self, node, scope):
        labels = {node.label}
        body = node.body
        while body.type == "Labeled":
            labels.add(body.label)
            body = body.body
        try:
            if body.type in ("For", "ForIn", "ForOf", "While", "DoWhile"):
                self.S[body.type](body, scope, labels)
            else:
                self.exec(body, scope)
        except _JSBreak as b:
            if b.label not in labels:
                raise

    def ex_With(self, node, scope):
        obj = self.ev(node.obj, scope)
        if obj is None or obj is UNDEF:
            throw_error("TypeError", "Cannot convert undefined or null to object")
        if not isinstance(obj, JSObject):
            obj = to_object(obj)
        inner = JSScope(scope)
        inner.vars = _WithVars(obj)                 # names resolve to the object's properties first
        self.exec(node.body, inner)

    def ex_While(self, node, scope, labels=None):
        test, body = node.test, node.body
        while to_boolean(self.ev(test, scope)):
            try:
                self.exec(body, scope)
            except _JSBreak as b:
                if b.label is None or (labels and b.label in labels):
                    break
                raise
            except _JSContinue as c:
                if c.label is None or (labels and c.label in labels):
                    continue
                raise

    def ex_DoWhile(self, node, scope, labels=None):
        test, body = node.test, node.body
        while True:
            try:
                self.exec(body, scope)
            except _JSBreak as b:
                if b.label is None or (labels and b.label in labels):
                    break
                raise
            except _JSContinue as c:
                if not (c.label is None or (labels and c.label in labels)):
                    raise
            if not to_boolean(self.ev(test, scope)):
                break

    def ex_For(self, node, scope, labels=None):
        loop = JSScope(scope)
        per_iteration = False
        if node.init is not None:
            init = node.init
            if init.type == "VarDecl" and init.kind in ("let", "const"):
                for name, kind in node.lex:
                    loop.vars[name] = TDZ
                    if kind == "const":
                        loop.consts = loop.consts or set()
                        loop.consts.add(name)
                per_iteration = init.kind == "let"
            self.exec(init, loop)
        cur = loop
        test, update, body = node.test, node.update, node.body
        while True:
            if test is not None and not to_boolean(self.ev(test, cur)):
                break
            try:
                self.exec(body, cur)
            except _JSBreak as b:
                if b.label is None or (labels and b.label in labels):
                    break
                raise
            except _JSContinue as c:
                if not (c.label is None or (labels and c.label in labels)):
                    raise
            if per_iteration:                      # each iteration gets its own copy of the loop variables
                nxt = JSScope(scope)
                nxt.vars = dict(cur.vars)
                nxt.consts = cur.consts
                cur = nxt
            if update is not None:
                self.ev(update, cur)

    def _loop_binding(self, node, scope, value):
        """Bind the loop variable of a for-in / for-of for one iteration; returns the scope to run the body in."""
        left = node.left
        if left.type == "VarDecl":
            it = JSScope(scope)
            self.bind(left.decls[0][0], value, it, left.kind)
            return it
        self.bind(left, value, scope, "assign")
        return scope

    def ex_ForIn(self, node, scope, labels=None):
        obj = self.ev(node.right, scope)
        for key in _js_for_in_keys(obj):
            it = self._loop_binding(node, scope, key)
            try:
                self.exec(node.body, it)
            except _JSBreak as b:
                if b.label is None or (labels and b.label in labels):
                    break
                raise
            except _JSContinue as c:
                if not (c.label is None or (labels and c.label in labels)):
                    raise

    def ex_ForOf(self, node, scope, labels=None):
        iterable = self.ev(node.right, scope)
        gen = js_iterate(iterable)
        try:
            for value in gen:
                it = self._loop_binding(node, scope, value)
                try:
                    self.exec(node.body, it)
                except _JSBreak as b:
                    if b.label is None or (labels and b.label in labels):
                        break
                    raise
                except _JSContinue as c:
                    if not (c.label is None or (labels and c.label in labels)):
                        raise
        finally:
            gen.close()

    def ex_Switch(self, node, scope):
        disc = self.ev(node.disc, scope)
        inner = JSScope(scope)
        self.declare_block(node, inner)
        matched = -1
        for i, (test, body) in enumerate(node.cases):
            if test is not None and strict_equals(disc, self.ev(test, inner)):
                matched = i
                break
        if matched < 0:
            for i, (test, body) in enumerate(node.cases):
                if test is None:
                    matched = i
                    break
        if matched < 0:
            return
        try:
            for test, body in node.cases[matched:]:
                for st in body:
                    self.exec(st, inner)
        except _JSBreak as b:
            if b.label is not None:
                raise

    def ex_Try(self, node, scope):
        try:
            try:
                self.ex_Block(node.block, scope)
            except JSThrow as e:
                if node.handler is None:
                    raise
                self.run_catch(node, scope, e.value)
            except RecursionError:
                if node.handler is None:
                    raise
                self.run_catch(node, scope, make_error("RangeError", "Maximum call stack size exceeded"))
        finally:
            if node.final is not None:
                self.ex_Block(node.final, scope)

    def run_catch(self, node, scope, value):
        cs = JSScope(scope)
        if node.param is not None:
            self.bind(node.param, value, cs, "let")
        self.ex_Block(node.handler, cs)

    # -- binding / destructuring ----------------------------------------------------------------------------
    def bind(self, pat, value, scope, kind):
        t = pat.type
        if t == "Ident":
            name = pat.name
            if kind == "var" or kind == "assign":
                js_assign(scope, name, value)
            else:
                scope.vars[name] = value
                if kind == "const":
                    if scope.consts is None:
                        scope.consts = set()
                    scope.consts.add(name)
        elif t == "Member":
            obj = self.ev(pat.obj, scope)
            set_member(obj, self.member_key(pat, scope), value)
        elif t == "AssignPattern":
            if value is UNDEF:
                value = self.ev(pat.default, scope)
                if pat.target.type == "Ident":
                    value = self.name_anonymous(value, pat.default, pat.target.name)
            self.bind(pat.target, value, scope, kind)
        elif t == "ArrayPattern":
            if value is None or value is UNDEF:
                throw_error("TypeError", f"{_js_expr_shown(value)} is not iterable")
            gen = js_iterate(value)
            try:
                for el in pat.elements:
                    if el is None:
                        next(gen, None)
                        continue
                    if el.type == "RestElement":
                        self.bind(el.target, JSArray(list(gen)), scope, kind)
                        break
                    try:
                        v = next(gen)
                    except StopIteration:
                        v = UNDEF
                    self.bind(el, v, scope, kind)
            finally:
                gen.close()
        elif t == "ObjectPattern":
            if value is None or value is UNDEF:
                throw_error("TypeError", f"Cannot destructure '{_js_expr_shown(value)}' as it is {_js_expr_shown(value)}.")
            used = []
            for (key, computed), target in pat.props:
                k = to_key(self.ev(key, scope)) if computed else key
                used.append(k)
                self.bind(target, get_member(value, k), scope, kind)
            if pat.rest is not None:
                rest = JSObject(_R.ObjectProto)
                if isinstance(value, JSObject):
                    for k in value.own_keys(True, True):
                        if k not in used:
                            rest.set_own(k, value.get(k))
                self.bind(pat.rest, rest, scope, kind)
        elif t == "RestElement":
            self.bind(pat.target, value, scope, kind)
        else:
            throw_error("SyntaxError", "Invalid destructuring target")

    # -- expressions ---------------------------------------------------------------------------------------------
    def ev_Num(self, node, scope):
        return node.value

    def ev_Str(self, node, scope):
        return node.value

    def ev_Bool(self, node, scope):
        return node.value

    def ev_Null(self, node, scope):
        return None

    def ev_Paren(self, node, scope):
        return self.E[node.expr.type](node.expr, scope)

    def ev_Ident(self, node, scope):
        name = node.name
        if name == "undefined":
            return UNDEF
        s = scope
        while s is not None:
            v = s.vars.get(name, MISSING)
            if v is not MISSING:
                if v is TDZ:
                    throw_error("ReferenceError", f"Cannot access '{name}' before initialization")
                return v
            s = s.parent
        return js_lookup(scope, name)

    def ev_This(self, node, scope):
        return js_get_this(scope)

    def ev_Template(self, node, scope):
        out = [node.cooked[0]]
        for i, e in enumerate(node.exprs):
            v = self.ev(e, scope)
            if type(v) is JSSymbol:
                throw_error("TypeError", "Cannot convert a Symbol value to a string")
            out.append(to_string(v))
            out.append(node.cooked[i + 1])
        return "".join(out)

    def ev_TaggedTemplate(self, node, scope):
        q = node.quasi
        strings = getattr(q, "_cache", None)
        if strings is None:
            strings = JSArray(list(q.cooked))
            strings.define("raw", JSArray(list(q.raw)), F_HIDDEN)
            q._cache = strings
        callee = node.tag
        if callee.type == "Member":
            obj = self.ev(callee.obj, scope)
            fn = get_member(obj, self.member_key(callee, scope))
            this = obj
        else:
            fn, this = self.ev(callee, scope), UNDEF
        args = [strings] + [self.ev(e, scope) for e in q.exprs]
        if not is_callable(fn):
            throw_error("TypeError", f"{_js_expr_text(callee)} is not a function")
        return fn.call(this, args)

    def ev_Regex(self, node, scope):
        return _R.new_regexp(node.pattern, node.flags)

    def ev_Array(self, node, scope):
        items = []
        for el in node.elements:
            if el is None:
                items.append(HOLE)
            elif el.type == "Spread":
                items.extend(js_iterate(self.ev(el.arg, scope)))
            else:
                items.append(self.E[el.type](el, scope))
        return JSArray(items)

    def ev_Object(self, node, scope):
        obj = JSObject(_R.ObjectProto)
        for p in node.props:
            kind = p.kind
            if kind == "spread":
                src = self.ev(p.value, scope)
                if isinstance(src, JSObject):
                    for k in src.own_keys(True, True):
                        obj.set_own(k, src.get(k))
                elif type(src) is str:
                    for i, ch in enumerate(src):
                        obj.set_own(str(i), ch)
                continue
            key = to_key(self.ev(p.key, scope)) if p.computed else p.key
            if kind == "init":
                if getattr(p, "method", False):
                    fn = JSFunction(p.value, scope, obj)
                    if p.value.name is None or p.computed:
                        fn.define("name", key if isinstance(key, str) else f"[{key.description}]", F_NONENUM | F_READONLY)
                    obj.set_own(key, fn)
                else:
                    value = self.E[p.value.type](p.value, scope)
                    if isinstance(key, str):
                        value = self.name_anonymous(value, p.value, key)
                    if key == "__proto__" and not p.computed and not p.shorthand:
                        if isinstance(value, JSObject) or value is None:
                            obj.proto = value
                    else:
                        obj.set_own(key, value)
            else:
                fn = JSFunction(p.value, scope, obj)
                fn.define("name", f"{kind} " + (key if isinstance(key, str) else f"[{key.description}]"), F_NONENUM | F_READONLY)
                cur = obj.props.get(key)
                acc = cur if isinstance(cur, JSAccessor) else JSAccessor()
                if kind == "get":
                    acc.get = fn
                else:
                    acc.set = fn
                obj.props[key] = acc
        return obj

    def ev_Func(self, node, scope):
        if node.name and node.kind == "function":
            inner = JSScope(scope)
            fn = JSFunction(node, inner)
            inner.vars[node.name] = fn
            return fn
        return JSFunction(node, scope)

    def ev_Class(self, node, scope):
        return self.eval_class(node, scope)

    def ev_Seq(self, node, scope):
        v = UNDEF
        for e in node.exprs:
            v = self.ev(e, scope)
        return v

    def ev_Cond(self, node, scope):
        if to_boolean(self.ev(node.test, scope)):
            return self.ev(node.cons, scope)
        return self.ev(node.alt, scope)

    def ev_Logical(self, node, scope):
        left = self.ev(node.left, scope)
        op = node.op
        if op == "&&":
            return self.ev(node.right, scope) if to_boolean(left) else left
        if op == "||":
            return left if to_boolean(left) else self.ev(node.right, scope)
        return self.ev(node.right, scope) if (left is None or left is UNDEF) else left

    def ev_Binary(self, node, scope):
        E = self.E
        left, right = node.left, node.right
        a = E[left.type](left, scope)
        b = E[right.type](right, scope)
        if type(a) is float and type(b) is float:
            op = node.op
            if op == "+":
                return a + b
            if op == "-":
                return a - b
            if op == "*":
                return a * b
            if op == "<":
                return a < b
            if op == ">":
                return a > b
            if op == "<=":
                return a <= b
            if op == ">=":
                return a >= b
            if op == "===" or op == "==":
                return a == b
            if op == "!==" or op == "!=":
                return a != b
        return _JS_BIN[node.op](a, b)

    def ev_Unary(self, node, scope):
        op = node.op
        arg = node.arg
        if op == "typeof":
            if arg.type == "Ident":
                try:
                    return js_typeof(self.ev(arg, scope))
                except JSThrow as e:
                    if arg.name not in ("undefined",) and isinstance(e.value, JSObject) and \
                            to_string(e.value.get("message")).endswith("is not defined"):
                        return "undefined"
                    raise
            return js_typeof(self.ev(arg, scope))
        if op == "delete":
            if arg.type == "Member":
                obj = self.ev(arg.obj, scope)
                key = self.member_key(arg, scope)
                if isinstance(obj, JSObject):
                    return obj.delete_own(key)
                return True
            if arg.type == "Chain":
                return True
            return True
        v = self.ev(arg, scope)
        if op == "!":
            return not to_boolean(v)
        if op == "-":
            n = to_numeric(v)
            return JSBigInt(-n) if type(n) is JSBigInt else -n
        if op == "+":
            return to_number(v)
        if op == "~":
            n = to_numeric(v)
            return JSBigInt(~n) if type(n) is JSBigInt else float(~to_int32(n))
        if op == "void":
            return UNDEF
        throw_error("SyntaxError", f"Unknown unary operator {op}")

    def ev_Update(self, node, scope):
        arg = node.arg
        delta = 1.0 if node.op == "++" else -1.0
        def bump(x):
            return JSBigInt(x + int(delta)) if type(x) is JSBigInt else x + delta
        if arg.type == "Ident":
            old = to_numeric(self.ev(arg, scope))
            js_assign(scope, arg.name, bump(old))
        else:
            obj = self.ev(arg.obj, scope)
            key = self.member_key(arg, scope)
            old = to_numeric(get_member(obj, key))
            set_member(obj, key, bump(old))
        return bump(old) if node.prefix else old

    def member_key(self, node, scope):
        if node.computed:
            k = self.ev(node.prop, scope)
            return k if type(k) is str else to_key(k)
        return node.prop

    def ev_Member(self, node, scope):
        o = node.obj
        if o.type == "Super":
            this_scope = _js_this_scope(scope)
            home = this_scope.fn.home if this_scope is not None and this_scope.fn is not None else None
            proto = home.proto if home is not None else None
            key = self.member_key(node, scope)
            return proto.get(key, js_get_this(scope)) if proto is not None else UNDEF
        obj = self.E[o.type](o, scope)
        if node.optional and (obj is None or obj is UNDEF):
            raise _JSShortCircuit()
        if node.computed:
            k = self.ev(node.prop, scope)
            tk = type(k)
            if tk is float:
                if obj.__class__ is JSArray:
                    items = obj.items
                    if 0 <= k < len(items):
                        i = int(k)
                        if i == k:
                            v = items[i]
                            return UNDEF if v is HOLE else v
                elif type(obj) is str and 0 <= k < len(obj) and int(k) == k:
                    return obj[int(k)]
            key = k if tk is str else to_key(k)
        else:
            key = node.prop
        if isinstance(obj, JSObject):
            return obj.get(key)
        return get_member(obj, key)

    def ev_Chain(self, node, scope):
        try:
            return self.ev(node.expr, scope)
        except _JSShortCircuit:
            return UNDEF

    def eval_args(self, args, scope):
        out = []
        E = self.E
        for a in args:
            if a.type == "Spread":
                out.extend(js_iterate(self.ev(a.arg, scope)))
            else:
                out.append(E[a.type](a, scope))
        return out

    def ev_Call(self, node, scope):
        callee = node.callee
        ct = callee.type
        while ct == "Paren":
            callee = callee.expr
            ct = callee.type
        if ct == "Member":
            if callee.obj.type == "Super":
                this = js_get_this(scope)
                fn = self.ev_Member(callee, scope)
            else:
                this = self.E[callee.obj.type](callee.obj, scope)
                if callee.optional and (this is None or this is UNDEF):
                    raise _JSShortCircuit()
                key = self.member_key(callee, scope)
                fn = this.get(key) if isinstance(this, JSObject) else get_member(this, key)
        elif ct == "Super":
            return self.super_call(node, scope)
        elif ct == "Ident":
            this = UNDEF
            fn = self.ev_Ident(callee, scope)
        else:
            this = UNDEF
            fn = self.ev(callee, scope)
        if node.optional and (fn is None or fn is UNDEF):
            raise _JSShortCircuit()
        args = self.eval_args(node.args, scope)
        if isinstance(fn, JSObject) and fn.is_callable:
            return fn.call(this, args)
        throw_error("TypeError", f"{_js_expr_text(callee)} is not a function")

    def super_call(self, node, scope):
        this_scope = _js_this_scope(scope)
        fn = this_scope.fn if this_scope is not None else None
        if fn is None or not fn.is_derived:
            throw_error("SyntaxError", "'super' keyword unexpected here")
        parent = fn.proto
        if not (isinstance(parent, JSObject) and parent.is_callable):
            throw_error("TypeError", "Super constructor is not a constructor")
        if this_scope.this is not UNINIT:
            throw_error("ReferenceError", "Super constructor may only be called once")
        args = self.eval_args(node.args, scope)
        obj = parent.construct(args, this_scope.new_target)
        this_scope.this = obj
        self.init_fields(fn, obj)
        return UNDEF

    def ev_New(self, node, scope):
        callee = self.ev(node.callee, scope)
        args = self.eval_args(node.args, scope)
        if not (isinstance(callee, JSObject) and callee.is_callable):
            throw_error("TypeError", f"{_js_expr_text(node.callee)} is not a constructor")
        return callee.construct(args, callee)

    def ev_NewTarget(self, node, scope):
        s = _js_this_scope(scope)
        return s.new_target if s is not None else UNDEF

    def ev_Super(self, node, scope):
        throw_error("SyntaxError", "'super' keyword unexpected here")

    def ev_Spread(self, node, scope):
        throw_error("SyntaxError", "Unexpected spread")

    def ex_ExportDefaultExpr(self, node, scope):
        value = self.ev(node.expr, scope)
        if isinstance(value, JSObject) and value.is_callable and value.get("name") == "":
            value.define("name", "default", F_HIDDEN)           # export default () => {} is named "default"
        dict.__setitem__(scope.vars, "*default*", value)

    def ev_ImportMeta(self, node, scope):
        mod = _module_of_scope(scope)
        if mod is None:
            throw_error("SyntaxError", "Cannot use 'import.meta' outside a module")
        return mod.import_meta()

    def ev_ImportCall(self, node, scope):
        spec = to_string(self.ev(node.arg, scope))
        mod = _module_of_scope(scope)
        engine = mod.engine if mod is not None else _MODULE_ENGINE[0]
        return engine.dynamic_import(spec, mod.url if mod is not None else engine.document_url)

    def ev_Await(self, node, scope):
        return js_await(self.ev(node.arg, scope))

    def ev_Yield(self, node, scope):
        coro = js_current_coroutine()
        if coro is None:
            throw_error("SyntaxError", "yield outside a generator")
        if node.delegate:
            iterable = self.ev(node.arg, scope)
            method = get_member(iterable, SYM_ITERATOR) if iterable is not None and iterable is not UNDEF else None
            if not is_callable(method):
                throw_error("TypeError", f"{_js_expr_shown(iterable)} is not iterable")
            it = method.call(iterable, [])
            nxt = it.get("next")
            received, mode = UNDEF, "next"
            while True:
                if mode == "next":
                    r = js_call(nxt, it, [received])
                elif mode == "throw":
                    thr = it.get("throw")
                    if not is_callable(thr):
                        ret = it.get("return")
                        if is_callable(ret):
                            ret.call(it, [])
                        throw_error("TypeError", "The iterator does not provide a 'throw' method")
                    r = thr.call(it, [received])
                if not isinstance(r, JSObject):
                    throw_error("TypeError", "Iterator result is not an object")
                if to_boolean(r.get("done")):
                    return r.get("value")
                try:
                    received = coro.suspend("yield", r.get("value"))
                    mode = "next"
                except JSThrow as e:
                    received, mode = e.value, "throw"
                except _JSGenReturn as gr:
                    ret = it.get("return")
                    if is_callable(ret):
                        ret.call(it, [gr.value])
                    raise
        value = UNDEF if node.arg is None else self.ev(node.arg, scope)
        return coro.suspend("yield", value)

    def ev_Assign(self, node, scope):
        op, target = node.op, node.target
        tt = target.type
        if op == "=":
            if tt == "Ident":
                value = self.ev(node.value, scope)
                value = self.name_anonymous(value, node.value, target.name)
                js_assign(scope, target.name, value)
                return value
            if tt == "Member":
                if target.obj.type == "Super":
                    value = self.ev(node.value, scope)
                    set_member(js_get_this(scope), self.member_key(target, scope), value)
                    return value
                obj = self.ev(target.obj, scope)
                key = self.member_key(target, scope)
                value = self.ev(node.value, scope)
                if not target.computed and key.__class__ is str and key[:1] == "#" and isinstance(obj, JSObject):
                    if not obj.has(key):
                        obj.define(key, value, F_NONENUM)
                        return value
                if isinstance(obj, JSObject):
                    obj.put(key, value)
                else:
                    set_member(obj, key, value)
                return value
            value = self.ev(node.value, scope)
            self.bind(target, value, scope, "assign")
            return value
        # compound assignment
        if tt == "Ident":
            old = self.ev_Ident(target, scope)
            if op in ("&&=", "||=", "??="):
                if (op == "&&=" and not to_boolean(old)) or (op == "||=" and to_boolean(old)) or \
                        (op == "??=" and not (old is None or old is UNDEF)):
                    return old
                value = self.name_anonymous(self.ev(node.value, scope), node.value, target.name)
            else:
                value = _JS_BIN[op[:-1]](old, self.ev(node.value, scope))
            js_assign(scope, target.name, value)
            return value
        obj = self.ev(target.obj, scope)
        key = self.member_key(target, scope)
        old = get_member(obj, key)
        if op in ("&&=", "||=", "??="):
            if (op == "&&=" and not to_boolean(old)) or (op == "||=" and to_boolean(old)) or \
                    (op == "??=" and not (old is None or old is UNDEF)):
                return old
            value = self.ev(node.value, scope)
        else:
            value = _JS_BIN[op[:-1]](old, self.ev(node.value, scope))
        set_member(obj, key, value)
        return value

    # -- classes ---------------------------------------------------------------------------------------------------------
    def eval_class(self, node, scope):
        cs = JSScope(scope)
        if node.name:
            cs.vars[node.name] = TDZ
        proto_parent, ctor_parent = _R.ObjectProto, _R.FunctionProto
        if node.superclass is not None:
            parent = self.ev(node.superclass, cs)
            if parent is None:
                proto_parent = None
            elif not (isinstance(parent, JSObject) and parent.is_callable):
                throw_error("TypeError", f"Class extends value {_js_expr_shown(parent)} is not a constructor or null")
            else:
                pp = parent.get("prototype")
                proto_parent = pp if isinstance(pp, JSObject) else None
                ctor_parent = parent
        proto = JSObject(proto_parent)
        ctor_node = node.ctor
        default = ctor_node is None
        if default:
            ctor_node = JSNode("Func", name=node.name, params=[], body=[], lex=[], funcs=[], vars=[],
                               is_async=False, is_gen=False, is_arrow=False, expr_body=False, kind="constructor",
                               strict=True, uses_args=False, src=node.src)
        else:
            ctor_node.name = node.name
        ctor_node.src = node.src
        fn = JSFunction(ctor_node, cs, proto)
        fn.proto = ctor_parent
        fn.is_class_ctor = True
        fn.is_derived = node.superclass is not None
        fn.default_ctor = default
        fn.define("prototype", proto, F_FROZEN)
        proto.define("constructor", fn, F_HIDDEN)
        statics = []
        for m in node.members:
            kind = m.kind
            target = fn if m.static else proto
            if kind == "static_block":
                statics.append((None, JSFunction(m.value, cs, target)))
                continue
            key = to_key(self.ev(m.key, cs)) if m.computed else m.key
            if kind == "field":
                init = JSFunction(m.value, cs, target) if m.value is not None else None
                if m.static:
                    statics.append((key, init))
                else:
                    fn.fields.append((key, init))
                continue
            f = JSFunction(m.value, cs, target)
            if m.value.name is None or m.computed:
                f.define("name", key if isinstance(key, str) else f"[{key.description}]", F_NONENUM | F_READONLY)
            if kind == "method":
                target.define(key, f, F_HIDDEN)
            else:
                f.define("name", f"{kind} " + (key if isinstance(key, str) else f"[{key.description}]"), F_NONENUM | F_READONLY)
                cur = target.props.get(key)
                acc = cur if isinstance(cur, JSAccessor) else JSAccessor()
                if kind == "get":
                    acc.get = f
                else:
                    acc.set = f
                target.define(key, acc, F_HIDDEN)
        if node.name:
            cs.vars[node.name] = fn
        for key, init in statics:
            if key is None:
                init.call(fn, [])
            else:
                value = init.call(fn, []) if init is not None else UNDEF
                fn.define(key, value, F_NONENUM if key.__class__ is str and key.startswith("#") else 0)
        return fn


_EV = _JSEval()


# ================================================================================= built-ins
class _JSRealm:
    pass


def _arg(args, i):
    return args[i] if i < len(args) else UNDEF


def _def(obj, name, length=0, flags=F_HIDDEN):
    """Decorator: define a native method `name` on `obj`."""
    def deco(fn):
        shown = name if isinstance(name, str) else f"[{name.description}]"
        obj.define(name, JSNative(shown, fn, length), flags)
        return fn
    return deco


def _getter(obj, name, setter=None):
    def deco(fn):
        shown = name if isinstance(name, str) else f"[{name.description}]"
        acc = JSAccessor(JSNative("get " + shown, fn, 0), JSNative("set " + shown, setter, 1) if setter else None)
        obj.define(name, acc, F_NONENUM)
        return fn
    return deco


def _proto_from(new_target, default):
    p = new_target.get("prototype") if isinstance(new_target, JSObject) else UNDEF
    return p if isinstance(p, JSObject) else default


def _make_ctor(R, name, call, construct, length, proto, make_global=True):
    ctor = JSNative(name, call, length, construct)
    ctor.define("prototype", proto, F_FROZEN)
    proto.define("constructor", ctor, F_HIDDEN)
    R.globals[name] = ctor
    return ctor


def js_new_object():
    return JSObject(_R.ObjectProto)


def js_obj(**kw):
    o = JSObject(_R.ObjectProto)
    for k, v in kw.items():
        o.props[k] = v
    return o


def js_array(items):
    return JSArray(list(items))


def _this_num(this, what="Number.prototype.valueOf"):
    if type(this) is float:
        return this
    if type(this) is int:
        return float(this)
    if isinstance(this, JSBox) and this.cls == "Number":
        return this.value
    throw_error("TypeError", f"{what} requires that 'this' be a Number")


def _from_descriptor(desc):
    if not isinstance(desc, JSObject):
        throw_error("TypeError", f"Property description must be an object: {_js_expr_shown(desc)}")
    return desc


def js_define_property(obj, key, desc):
    desc = _from_descriptor(desc)
    cur = obj.get_own_prop(key)
    exists = cur is not MISSING
    if exists and obj.flags(key) & F_NONCONFIG:
        # only allowed to change value when writable
        if desc.has("get") or desc.has("set") or (desc.has("configurable") and to_boolean(desc.get("configurable"))):
            throw_error("TypeError", f"Cannot redefine property: {key if isinstance(key, str) else 'symbol'}")
        if not (obj.flags(key) & F_READONLY) and desc.has("value"):
            obj.define(key, desc.get("value"), obj.flags(key))
            return
        if obj.flags(key) & F_READONLY and desc.has("value") and not same_value(desc.get("value"), cur):
            throw_error("TypeError", f"Cannot redefine property: {key if isinstance(key, str) else 'symbol'}")
        return
    if not exists and not obj.extensible:
        throw_error("TypeError", f"Cannot define property {key if isinstance(key, str) else 'symbol'}, object is not extensible")
    flags = obj.flags(key) if exists else (F_NONENUM | F_READONLY | F_NONCONFIG)

    def setflag(name, bit, invert=False):
        nonlocal flags
        if desc.has(name):
            on = to_boolean(desc.get(name))
            if invert:
                on = not on
            flags = (flags | bit) if on else (flags & ~bit)
    setflag("enumerable", F_NONENUM, True)
    setflag("configurable", F_NONCONFIG, True)
    if desc.has("get") or desc.has("set"):
        g, s = desc.get("get"), desc.get("set")
        acc = cur if isinstance(cur, JSAccessor) else JSAccessor()
        if desc.has("get"):
            acc.get = g if is_callable(g) else None
        if desc.has("set"):
            acc.set = s if is_callable(s) else None
        flags &= ~F_READONLY
        obj.define(key, acc, flags)
        return
    setflag("writable", F_READONLY, True)
    if desc.has("value"):
        value = desc.get("value")
    else:
        value = UNDEF if (not exists or isinstance(cur, JSAccessor)) else cur
    obj.define(key, value, flags)


def js_get_descriptor(obj, key):
    v = obj.get_own_prop(key)
    if v is MISSING:
        return UNDEF
    flags = obj.flags(key)
    d = JSObject(_R.ObjectProto)
    if isinstance(v, JSAccessor):
        d.props["get"] = v.get if v.get else UNDEF
        d.props["set"] = v.set if v.set else UNDEF
    else:
        d.props["value"] = v
        d.props["writable"] = not (flags & F_READONLY)
    d.props["enumerable"] = not (flags & F_NONENUM)
    d.props["configurable"] = not (flags & F_NONCONFIG)
    return d


def js_freeze(o):
    if not isinstance(o, JSObject):
        return o
    for k in o.own_keys(True, True, enumerable_only=False):
        if k == "length" and isinstance(o, JSArray):
            continue
        v = o.get_own_prop(k)
        if o.attrs is None:
            o.attrs = {}
        o.attrs[k] = o.attrs.get(k, 0) | F_NONCONFIG | (0 if isinstance(v, JSAccessor) else F_READONLY)
    if isinstance(o, JSArray):
        o.frozen = True
    o.extensible = False
    return o


def js_is_frozen(o):
    if not isinstance(o, JSObject):
        return True
    if o.extensible:
        return False
    if isinstance(o, JSArray) and not o.frozen and o.items:
        return False
    for k in o.props:
        v = o.props[k]
        f = o.flags(k)
        if not (f & F_NONCONFIG) or (not isinstance(v, JSAccessor) and not (f & F_READONLY)):
            return False
    return True


def js_own_enumerable(o, kind):
    """Object.keys / values / entries on any value."""
    if type(o) is str:
        o = to_object(o)
    elif not isinstance(o, JSObject):
        o = to_object(o)
    out = []
    for k in o.own_keys(True, False):
        if kind == "keys":
            out.append(k)
        else:
            v = o.get(k)
            out.append(v if kind == "values" else JSArray([k, v]))
    return JSArray(out)


def _js_instance_of_native(cls_name):
    return lambda v: isinstance(v, JSObject) and v.cls == cls_name


# ------------------------------------------------------------------------------ realm
def _init_bigint(R):
    P = R.BigIntProto = JSObject(R.ObjectProto)

    def call(this, args):
        return js_to_bigint(_arg(args, 0))

    def construct(args, nt):
        throw_error("TypeError", "BigInt is not a constructor")
    B = _make_ctor(R, "BigInt", call, construct, 1, P)

    def this_big(this):
        if type(this) is JSBigInt:
            return this
        if isinstance(this, JSBox) and type(this.value) is JSBigInt:
            return this.value
        throw_error("TypeError", "BigInt.prototype method called on incompatible receiver")

    @_def(B, "asUintN", 2)
    def _(this, args):
        bits = to_int(_arg(args, 0))
        return JSBigInt(int(js_to_bigint(_arg(args, 1))) % (1 << bits)) if bits > 0 else JSBigInt(0)

    @_def(B, "asIntN", 2)
    def _(this, args):
        bits = to_int(_arg(args, 0))
        if bits <= 0:
            return JSBigInt(0)
        m = int(js_to_bigint(_arg(args, 1))) % (1 << bits)
        return JSBigInt(m - (1 << bits) if m >= 1 << (bits - 1) else m)

    @_def(P, "toString", 0)
    def _(this, args):
        n = int(this_big(this))
        radix = 10 if _arg(args, 0) is UNDEF else to_int(args[0])
        if not 2 <= radix <= 36:
            throw_error("RangeError", "toString() radix must be between 2 and 36")
        if radix == 10:
            return str(n)
        digits, out, m = "0123456789abcdefghijklmnopqrstuvwxyz", "", abs(n)
        while m:
            m, r = divmod(m, radix)
            out = digits[r] + out
        return ("-" if n < 0 else "") + (out or "0")

    @_def(P, "toLocaleString", 0)
    def _(this, args):
        return f"{int(this_big(this)):,}"

    @_def(P, "valueOf", 0)
    def _(this, args):
        return this_big(this)
    P.define(SYM_TO_STRING_TAG, "BigInt", F_NONENUM | F_READONLY)


# ============================================================================== ArrayBuffer, typed arrays, DataView
import struct as _jsstruct

_TA_SPECS = {
    "Int8Array": ("b", 1, "int"), "Uint8Array": ("B", 1, "int"), "Uint8ClampedArray": ("B", 1, "clamp"),
    "Int16Array": ("h", 2, "int"), "Uint16Array": ("H", 2, "int"), "Int32Array": ("i", 4, "int"),
    "Uint32Array": ("I", 4, "int"), "Float32Array": ("f", 4, "float"), "Float64Array": ("d", 8, "float"),
    "BigInt64Array": ("q", 8, "big"), "BigUint64Array": ("Q", 8, "big"),
}


def _ta_coerce(spec, v):
    """A JS value as the Python number to store for an element of this kind."""
    code, size, kind = spec
    if kind == "big":
        m = int(js_to_bigint(v)) & ((1 << 64) - 1)
        return m - (1 << 64) if code == "q" and m >= 1 << 63 else m
    n = to_number(v)
    if kind == "float":
        return n
    if kind == "clamp":
        return 0 if n != n or n <= 0 else 255 if n >= 255 else int(round(n))
    if n != n or n in (_INF, -_INF):
        return 0
    m = int(n) & ((1 << (size * 8)) - 1)
    return m - (1 << (size * 8)) if code.islower() and m >= 1 << (size * 8 - 1) else m


def _ta_pack(fmt, data, pos, value):
    try:
        _jsstruct.pack_into(fmt, data, pos, value)
    except OverflowError:
        _jsstruct.pack_into(fmt, data, pos, _INF if value > 0 else -_INF)


def _ta_wrap(kind, v):
    return JSBigInt(v) if kind == "big" else float(v)


class JSArrayBuffer(JSObject):
    def __init__(self, proto, n=0):
        super().__init__(proto, "ArrayBuffer")
        self.data = bytearray(n)


class JSTypedArray(JSObject):
    def __init__(self, proto, name, buf, off, n):
        super().__init__(proto, name)
        self.tname, self.buf, self.off, self.n = name, buf, off, n
        self.spec = _TA_SPECS[name]
        self.code, self.size, self.kind = self.spec
        self.fmt = "<" + self.code

    def item(self, i):
        return _ta_wrap(self.kind, _jsstruct.unpack_from(self.fmt, self.buf.data, self.off + i * self.size)[0])

    def put_item(self, i, value):
        _ta_pack(self.fmt, self.buf.data, self.off + i * self.size, _ta_coerce(self.spec, value))

    def to_list(self):
        raw = _jsstruct.unpack_from(f"<{self.n}{self.code}", self.buf.data, self.off)
        return [JSBigInt(x) for x in raw] if self.kind == "big" else [float(x) for x in raw]

    def get_own_prop(self, key):
        if key.__class__ is str and key and key[0].isdigit():
            i = _js_array_index(key)
            if i >= 0:
                return self.item(i) if i < self.n else MISSING
        return self.props.get(key, MISSING)

    def set_own(self, key, value):
        if key.__class__ is str and key and key[0].isdigit():
            i = _js_array_index(key)
            if i >= 0:
                if i < self.n:
                    self.put_item(i, value)
                return
        JSObject.set_own(self, key, value)

    def delete_own(self, key):
        if key.__class__ is str and key and key[0].isdigit() and _js_array_index(key) >= 0:
            return _js_array_index(key) >= self.n
        return JSObject.delete_own(self, key)

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        keys = [str(i) for i in range(self.n)] if strings else []
        return keys + JSObject.own_keys(self, strings, symbols, enumerable_only)


class JSDataView(JSObject):
    def __init__(self, proto, buf, off, n):
        super().__init__(proto, "DataView")
        self.buf, self.off, self.n = buf, off, n


def _to_index(v, what="length"):
    if v is UNDEF:
        return 0
    n = to_number(v)
    n = 0 if n != n else int(n) if n not in (_INF, -_INF) else (1 << 40) * (1 if n > 0 else -1)
    if n < 0 or n > 4294967296:
        throw_error("RangeError", f"Invalid {what}: {n}")
    return n


def _rel_index(v, n, default):
    if v is UNDEF:
        return default
    x = to_number(v)
    x = 0 if x != x else int(x) if x not in (_INF, -_INF) else (n if x > 0 else -n - 1)
    return max(n + x, 0) if x < 0 else min(x, n)


def _init_typed(R):
    R.typed_protos = {}

    def not_callable(name):
        def f(this, args):
            throw_error("TypeError", f"Constructor {name} requires 'new'")
        return f

    # ---- ArrayBuffer ------------------------------------------------------------------------------
    AP = R.ArrayBufferProto = JSObject(R.ObjectProto)

    def ab_construct(args, nt):
        return JSArrayBuffer(_proto_from(nt, AP), _to_index(_arg(args, 0), "array buffer length"))
    AB = _make_ctor(R, "ArrayBuffer", not_callable("ArrayBuffer"), ab_construct, 1, AP)

    def this_ab(this):
        if not isinstance(this, JSArrayBuffer):
            throw_error("TypeError", "Method ArrayBuffer.prototype method called on incompatible receiver")
        return this

    @_getter(AP, "byteLength")
    def _(this, args):
        return float(len(this_ab(this).data))

    @_def(AP, "slice", 2)
    def _(this, args):
        b = this_ab(this)
        n = len(b.data)
        s, e = _rel_index(_arg(args, 0), n, 0), _rel_index(_arg(args, 1), n, n)
        out = JSArrayBuffer(AP, 0)
        out.data = bytearray(b.data[s:max(e, s)])
        return out
    AP.define(SYM_TO_STRING_TAG, "ArrayBuffer", F_NONENUM | F_READONLY)

    @_def(AB, "isView", 1)
    def _(this, args):
        return isinstance(_arg(args, 0), (JSTypedArray, JSDataView))
    R.globals["SharedArrayBuffer"] = AB

    # ---- %TypedArray% -------------------------------------------------------------------------------
    TP = JSObject(R.ObjectProto)
    TA = JSNative("TypedArray", not_callable("TypedArray"), 0, lambda a, nt: throw_error("TypeError", "Abstract class TypedArray not directly constructable"))
    TA.define("prototype", TP, F_FROZEN)
    TP.define("constructor", TA, F_HIDDEN)

    def this_ta(this):
        if not isinstance(this, JSTypedArray):
            throw_error("TypeError", "this is not a typed array.")
        return this

    def make(name, values, proto=None):
        spec = _TA_SPECS[name]
        buf = JSArrayBuffer(AP, len(values) * spec[1])
        ta = JSTypedArray(proto or R.typed_protos[name], name, buf, 0, len(values))
        fmt, data, size = ta.fmt, buf.data, spec[1]
        for i, v in enumerate(values):
            _ta_pack(fmt, data, i * size, _ta_coerce(spec, v))
        return ta

    def like(ta, values):
        return make(ta.tname, values)

    def values_of(src):
        if isinstance(src, JSTypedArray):
            return src.to_list()
        if isinstance(src, JSArray) and R.array_iter_pristine():
            return [UNDEF if v is HOLE else v for v in src.items]
        if isinstance(src, str) or (isinstance(src, JSObject) and src.has(SYM_ITERATOR)):
            return list(js_iterate(src))
        if isinstance(src, JSObject):
            return [src.get(str(i)) for i in range(to_int(src.get("length")))]
        return []

    @_getter(TP, "length")
    def _(this, args):
        return float(this_ta(this).n)

    @_getter(TP, "byteLength")
    def _(this, args):
        t = this_ta(this)
        return float(t.n * t.size)

    @_getter(TP, "byteOffset")
    def _(this, args):
        return float(this_ta(this).off)

    @_getter(TP, "buffer")
    def _(this, args):
        return this_ta(this).buf

    @_getter(TP, SYM_TO_STRING_TAG)
    def _(this, args):
        return this.tname if isinstance(this, JSTypedArray) else UNDEF

    @_def(TP, "set", 1)
    def _(this, args):
        t = this_ta(this)
        vals = values_of(_arg(args, 0))
        off = _to_index(_arg(args, 1), "offset")
        if off + len(vals) > t.n:
            throw_error("RangeError", "offset is out of bounds")
        for i, v in enumerate(vals):
            t.put_item(off + i, v)
        return UNDEF

    @_def(TP, "subarray", 2)
    def _(this, args):
        t = this_ta(this)
        s, e = _rel_index(_arg(args, 0), t.n, 0), _rel_index(_arg(args, 1), t.n, t.n)
        return JSTypedArray(t.proto, t.tname, t.buf, t.off + s * t.size, max(e - s, 0))

    @_def(TP, "slice", 2)
    def _(this, args):
        t = this_ta(this)
        s, e = _rel_index(_arg(args, 0), t.n, 0), _rel_index(_arg(args, 1), t.n, t.n)
        return like(t, t.to_list()[s:max(e, s)])

    @_def(TP, "fill", 1)
    def _(this, args):
        t = this_ta(this)
        s, e = _rel_index(_arg(args, 1), t.n, 0), _rel_index(_arg(args, 2), t.n, t.n)
        coerced = _ta_coerce(t.spec, _arg(args, 0))
        for i in range(s, e):
            _ta_pack(t.fmt, t.buf.data, t.off + i * t.size, coerced)
        return this

    @_def(TP, "copyWithin", 2)
    def _(this, args):
        t = this_ta(this)
        to, s = _rel_index(_arg(args, 0), t.n, 0), _rel_index(_arg(args, 1), t.n, 0)
        e = _rel_index(_arg(args, 2), t.n, t.n)
        count = min(e - s, t.n - to)
        if count > 0:
            chunk = bytes(t.buf.data[t.off + s * t.size:t.off + (s + count) * t.size])
            t.buf.data[t.off + to * t.size:t.off + (to + count) * t.size] = chunk
        return this

    @_def(TP, "reverse", 0)
    def _(this, args):
        t = this_ta(this)
        for i, v in enumerate(reversed(t.to_list())):
            t.put_item(i, v)
        return this

    def default_key(v):
        return (1, 0) if v != v else (0, float(v)) if type(v) is not JSBigInt else (0, int(v))

    def sorted_values(t, cmp):
        vals = t.to_list()
        if cmp is UNDEF:
            return sorted(vals, key=default_key)
        import functools
        fn = _need_callable(cmp)
        return sorted(vals, key=functools.cmp_to_key(lambda a, b: (lambda r: -1 if r < 0 else 1 if r > 0 else 0)(to_number(fn.call(UNDEF, [a, b])))))

    @_def(TP, "sort", 1)
    def _(this, args):
        t = this_ta(this)
        for i, v in enumerate(sorted_values(t, _arg(args, 0))):
            t.put_item(i, v)
        return this

    @_def(TP, "toSorted", 1)
    def _(this, args):
        t = this_ta(this)
        return like(t, sorted_values(t, _arg(args, 0)))

    @_def(TP, "toReversed", 0)
    def _(this, args):
        t = this_ta(this)
        return like(t, list(reversed(t.to_list())))

    @_def(TP, "with", 2)
    def _(this, args):
        t = this_ta(this)
        vals = t.to_list()
        i = to_int(_arg(args, 0))
        i = i + t.n if i < 0 else i
        if not 0 <= i < t.n:
            throw_error("RangeError", "Invalid typed array index")
        vals[i] = _arg(args, 1)
        return like(t, vals)

    @_def(TP, "at", 1)
    def _(this, args):
        t = this_ta(this)
        i = to_int(_arg(args, 0))
        i = i + t.n if i < 0 else i
        return t.item(i) if 0 <= i < t.n else UNDEF

    @_def(TP, "join", 1)
    def _(this, args):
        sep = "," if _arg(args, 0) is UNDEF else to_string(args[0])
        return sep.join(to_string(v) for v in this_ta(this).to_list())
    TP.define("toString", TP.props["join"], F_HIDDEN)

    @_def(TP, "toLocaleString", 0)
    def _(this, args):
        return ",".join(js_locale_number(v) if type(v) is float else f"{int(v):,}" for v in this_ta(this).to_list())

    def search(name, from_end=False):
        def native(this, args):
            t = this_ta(this)
            vals = t.to_list()
            target = _arg(args, 0)
            n = len(vals)
            idxs = range(n - 1, -1, -1) if from_end else range(n)
            if len(args) > 1:
                start = _rel_index(args[1], n, 0 if not from_end else n - 1)
                idxs = range(min(start, n - 1), -1, -1) if from_end else range(start, n)
            for i in idxs:
                if (same_value_zero(vals[i], target) if name == "includes" else strict_equals(vals[i], target)):
                    return True if name == "includes" else float(i)
            return False if name == "includes" else -1.0
        return native
    for nm, fe in (("indexOf", False), ("lastIndexOf", True), ("includes", False)):
        TP.define(nm, JSNative(nm, search(nm, fe), 1), F_HIDDEN)

    def iterating(name, body):
        def native(this, args):
            t = this_ta(this)
            fn = _need_callable(_arg(args, 0))
            return body(t, fn, _arg(args, 1), this)
        TP.define(name, JSNative(name, native, 1), F_HIDDEN)

    def b_forEach(t, fn, th, this):
        for i, v in enumerate(t.to_list()):
            fn.call(th, [v, float(i), this])
        return UNDEF
    iterating("forEach", b_forEach)
    iterating("map", lambda t, fn, th, this: like(t, [fn.call(th, [v, float(i), this]) for i, v in enumerate(t.to_list())]))
    iterating("filter", lambda t, fn, th, this: like(t, [v for i, v in enumerate(t.to_list()) if to_boolean(fn.call(th, [v, float(i), this]))]))
    iterating("every", lambda t, fn, th, this: all(to_boolean(fn.call(th, [v, float(i), this])) for i, v in enumerate(t.to_list())))
    iterating("some", lambda t, fn, th, this: any(to_boolean(fn.call(th, [v, float(i), this])) for i, v in enumerate(t.to_list())))

    def finder(last, want_index):
        def body(t, fn, th, this):
            vals = list(enumerate(t.to_list()))
            for i, v in (reversed(vals) if last else vals):
                if to_boolean(fn.call(th, [v, float(i), this])):
                    return float(i) if want_index else v
            return -1.0 if want_index else UNDEF
        return body
    iterating("find", finder(False, False))
    iterating("findIndex", finder(False, True))
    iterating("findLast", finder(True, False))
    iterating("findLastIndex", finder(True, True))

    def reducer(right):
        def native(this, args):
            t = this_ta(this)
            fn = _need_callable(_arg(args, 0))
            vals = list(enumerate(t.to_list()))
            if right:
                vals.reverse()
            if len(args) > 1:
                acc = args[1]
            elif vals:
                acc = vals.pop(0)[1]
            else:
                throw_error("TypeError", "Reduce of empty array with no initial value")
            for i, v in vals:
                acc = fn.call(UNDEF, [acc, v, float(i), this])
            return acc
        return native
    TP.define("reduce", JSNative("reduce", reducer(False), 1), F_HIDDEN)
    TP.define("reduceRight", JSNative("reduceRight", reducer(True), 1), F_HIDDEN)

    def iterator(kind):
        def native(this, args):
            t = this_ta(this)

            def gen():
                for i in range(t.n):
                    yield float(i) if kind == "keys" else t.item(i) if kind == "values" else JSArray([float(i), t.item(i)])
            return js_make_iterator(gen(), R.ArrayIteratorProto)
        return native
    for kind in ("keys", "values", "entries"):
        TP.define(kind, JSNative(kind, iterator(kind), 0), F_HIDDEN)
    TP.define(SYM_ITERATOR, TP.props["values"], F_HIDDEN)

    # ---- the concrete constructors ----------------------------------------------------------------------
    for name, spec in _TA_SPECS.items():
        P = JSObject(TP)
        R.typed_protos[name] = P
        size = spec[1]

        def construct(args, nt, name=name, P=P, size=size):
            proto = _proto_from(nt, P)
            a = _arg(args, 0)
            if isinstance(a, JSArrayBuffer):
                off = _to_index(_arg(args, 1), "offset")
                if off % size:
                    throw_error("RangeError", f"start offset of {name} should be a multiple of {size}")
                if _arg(args, 2) is UNDEF:
                    if (len(a.data) - off) % size or off > len(a.data):
                        throw_error("RangeError", f"byte length of {name} should be a multiple of {size}")
                    n = (len(a.data) - off) // size
                else:
                    n = _to_index(args[2], "typed array length")
                if off + n * size > len(a.data):
                    throw_error("RangeError", f"Invalid typed array length: {n}")
                return JSTypedArray(proto, name, a, off, n)
            if not isinstance(a, JSObject):
                n = _to_index(a, "typed array length")
                if n * size > 2_000_000_000:
                    throw_error("RangeError", f"Array buffer allocation failed")
                return JSTypedArray(proto, name, JSArrayBuffer(AP, n * size), 0, n)
            return make(name, values_of(a), proto)
        C = _make_ctor(R, name, not_callable(name), construct, 3, P)
        C.proto = TA
        C.define("BYTES_PER_ELEMENT", float(size), F_FROZEN)
        P.define("BYTES_PER_ELEMENT", float(size), F_FROZEN)
        C.ta_name = name

    @_def(TA, "from", 1)
    def _(this, args):
        vals = values_of(_arg(args, 0))
        fn = _arg(args, 1)
        if fn is not UNDEF:
            fn = _need_callable(fn)
            vals = [fn.call(_arg(args, 2), [v, float(i)]) for i, v in enumerate(vals)]
        return make(getattr(this, "ta_name", "Uint8Array"), vals)

    @_def(TA, "of", 0)
    def _(this, args):
        return make(getattr(this, "ta_name", "Uint8Array"), list(args))

    # ---- DataView ---------------------------------------------------------------------------------------------
    DP = JSObject(R.ObjectProto)

    def dv_construct(args, nt):
        b = _arg(args, 0)
        if not isinstance(b, JSArrayBuffer):
            throw_error("TypeError", "First argument to DataView constructor must be an ArrayBuffer")
        off = _to_index(_arg(args, 1), "DataView offset")
        n = (len(b.data) - off) if _arg(args, 2) is UNDEF else _to_index(args[2], "DataView length")
        if off > len(b.data) or off + n > len(b.data):
            throw_error("RangeError", f"Start offset {off} is outside the bounds of the buffer")
        return JSDataView(_proto_from(nt, DP), b, off, n)
    _make_ctor(R, "DataView", not_callable("DataView"), dv_construct, 1, DP)

    def this_dv(this):
        if not isinstance(this, JSDataView):
            throw_error("TypeError", "Receiver is not a DataView")
        return this

    @_getter(DP, "buffer")
    def _(this, args):
        return this_dv(this).buf

    @_getter(DP, "byteLength")
    def _(this, args):
        return float(this_dv(this).n)

    @_getter(DP, "byteOffset")
    def _(this, args):
        return float(this_dv(this).off)
    DP.define(SYM_TO_STRING_TAG, "DataView", F_NONENUM | F_READONLY)
    for nm, code, size, kind in (("Int8", "b", 1, "int"), ("Uint8", "B", 1, "int"), ("Int16", "h", 2, "int"), ("Uint16", "H", 2, "int"),
                                 ("Int32", "i", 4, "int"), ("Uint32", "I", 4, "int"), ("Float32", "f", 4, "float"),
                                 ("Float64", "d", 8, "float"), ("BigInt64", "q", 8, "big"), ("BigUint64", "Q", 8, "big")):
        def getter(code=code, size=size, kind=kind):
            def native(this, args):
                dv = this_dv(this)
                pos = _to_index(_arg(args, 0), "offset")
                if pos + size > dv.n:
                    throw_error("RangeError", "Offset is outside the bounds of the DataView")
                little = to_boolean(_arg(args, 1))
                return _ta_wrap(kind, _jsstruct.unpack_from(("<" if little else ">") + code, dv.buf.data, dv.off + pos)[0])
            return native

        def setter(code=code, size=size, kind=kind):
            def native(this, args):
                dv = this_dv(this)
                pos = _to_index(_arg(args, 0), "offset")
                value = _ta_coerce((code, size, kind), _arg(args, 1))
                if pos + size > dv.n:
                    throw_error("RangeError", "Offset is outside the bounds of the DataView")
                _ta_pack(("<" if to_boolean(_arg(args, 2)) else ">") + code, dv.buf.data, dv.off + pos, value)
                return UNDEF
            return native
        DP.define("get" + nm, JSNative("get" + nm, getter(), 1), F_HIDDEN)
        DP.define("set" + nm, JSNative("set" + nm, setter(), 2), F_HIDDEN)

    # ---- random bytes and hashes for crypto (the JS side is a polyfill) -------------------------------------
    def urandom(this, args):
        t = _arg(args, 0)
        if not isinstance(t, JSTypedArray):
            throw_error("TypeError", "The data argument must be an integer-type TypedArray")
        raw = _jsos.urandom(t.n * t.size)
        t.buf.data[t.off:t.off + t.n * t.size] = raw
        return t
    R.globals["__urandom"] = JSNative("__urandom", urandom, 1)

    def digest(this, args):
        import hashlib
        alg = to_string(_arg(args, 0)).upper().replace("-", "")
        src = _arg(args, 1)
        data = bytes(src.buf.data[src.off:src.off + src.n * src.size]) if isinstance(src, JSTypedArray) else \
            bytes(src.data) if isinstance(src, JSArrayBuffer) else b""
        name = {"SHA1": "sha1", "SHA256": "sha256", "SHA384": "sha384", "SHA512": "sha512"}.get(alg)
        if name is None:
            throw_error("TypeError", f"Unrecognized algorithm name {alg}")
        out = JSArrayBuffer(AP, 0)
        out.data = bytearray(hashlib.new(name, data).digest())
        return out
    R.globals["__digest"] = JSNative("__digest", digest, 2)

    # ---- small standard-library gaps ---------------------------------------------------------------------------
    num = R.globals.get("Number")
    if num is not None:
        for nm in ("parseFloat", "parseInt"):
            if R.globals.get(nm) is not None and not num.has_own(nm):
                num.define(nm, R.globals[nm], F_HIDDEN)

    @_def(R.StringProto, "isWellFormed", 0)
    def _(this, args):
        return not any(0xD800 <= ord(c) <= 0xDFFF for c in to_string(this))

    @_def(R.StringProto, "toWellFormed", 0)
    def _(this, args):
        return "".join("\ufffd" if 0xD800 <= ord(c) <= 0xDFFF else c for c in to_string(this))


def _init_realm():
    global _R
    if _R is not None:
        return _R
    R = _JSRealm()
    _R = R
    R.globals = {}
    R.ObjectProto = JSObject(None)
    R.FunctionProto = JSFunctionBase(R.ObjectProto)
    R.FunctionProto.call = lambda this, args: UNDEF
    R.ArrayProto = JSObject(R.ObjectProto, "Array")
    R.StringProto = JSBox("", R.ObjectProto, "String")
    R.NumberProto = JSBox(0.0, R.ObjectProto, "Number")
    R.BooleanProto = JSBox(False, R.ObjectProto, "Boolean")
    R.SymbolProto = JSObject(R.ObjectProto)
    R.ErrorProto = JSObject(R.ObjectProto)
    R.IteratorProto = JSObject(R.ObjectProto)
    R.GeneratorProto = JSObject(R.IteratorProto)
    R.error_protos = {}
    R.default_has_instance = None
    R._array_iter = None
    for init in (_init_object, _init_function, _init_symbol, _init_error, _init_boolean, _init_number,
                 _init_math, _init_globals, _init_array, _init_string, _init_collections, _init_bigint, _init_typed, _init_json,
                 _init_regexp, _init_date, _init_promise, _init_reflect, _init_iterators, _init_console):
        init(R)

    def pristine():
        return R.ArrayProto.props.get(SYM_ITERATOR) is R._array_iter
    R.array_iter_pristine = pristine
    return R


# ------------------------------------------------------------------------------ Object
def _init_object(R):
    P = R.ObjectProto

    def call(this, args):
        v = _arg(args, 0)
        if v is None or v is UNDEF:
            return JSObject(R.ObjectProto)
        return to_object(v)

    def construct(args, nt):
        v = _arg(args, 0)
        if (v is None or v is UNDEF):
            return JSObject(_proto_from(nt, R.ObjectProto))
        return to_object(v)
    O = _make_ctor(R, "Object", call, construct, 1, P)

    @_def(P, "hasOwnProperty", 1)
    def _(this, args):
        return to_object(this).has_own(to_key(_arg(args, 0)))

    @_def(P, "isPrototypeOf", 1)
    def _(this, args):
        v = _arg(args, 0)
        if not isinstance(v, JSObject):
            return False
        o = v.proto
        while o is not None:
            if o is this:
                return True
            o = o.proto
        return False

    @_def(P, "propertyIsEnumerable", 1)
    def _(this, args):
        o = to_object(this)
        k = to_key(_arg(args, 0))
        return o.has_own(k) and not (o.flags(k) & F_NONENUM)

    @_def(P, "valueOf")
    def _(this, args):
        return to_object(this)

    @_def(P, "toLocaleString")
    def _(this, args):
        return js_call(get_member(this, "toString"), this, [])

    @_def(P, "toString")
    def _(this, args):
        if this is UNDEF:
            return "[object Undefined]"
        if this is None:
            return "[object Null]"
        o = to_object(this)
        tag = o.get(SYM_TO_STRING_TAG)
        if isinstance(tag, str):
            return f"[object {tag}]"
        cls = o.cls
        if cls in ("Array", "Function", "Error", "Boolean", "Number", "String", "Date", "RegExp", "Arguments"):
            return f"[object {cls}]"
        return "[object Object]"

    def get_proto(this, args):
        o = to_object(this)
        return o.proto
    def set_proto(this, args):
        v = _arg(args, 0)
        if isinstance(this, JSObject) and (isinstance(v, JSObject) or v is None):
            this.proto = v
        return UNDEF
    P.define("__proto__", JSAccessor(JSNative("get __proto__", get_proto), JSNative("set __proto__", set_proto, 1)), F_NONENUM)

    @_def(O, "keys", 1)
    def _(this, args):
        return js_own_enumerable(_arg(args, 0), "keys")

    @_def(O, "values", 1)
    def _(this, args):
        return js_own_enumerable(_arg(args, 0), "values")

    @_def(O, "entries", 1)
    def _(this, args):
        return js_own_enumerable(_arg(args, 0), "entries")

    @_def(O, "assign", 2)
    def _(this, args):
        target = to_object(_arg(args, 0))
        for src in args[1:]:
            if src is None or src is UNDEF:
                continue
            s = to_object(src)
            for k in s.own_keys(True, True):
                target.put(k, s.get(k))
        return target

    @_def(O, "freeze", 1)
    def _(this, args):
        return js_freeze(_arg(args, 0))

    @_def(O, "isFrozen", 1)
    def _(this, args):
        return js_is_frozen(_arg(args, 0))

    @_def(O, "seal", 1)
    def _(this, args):
        o = _arg(args, 0)
        if isinstance(o, JSObject):
            for k in o.own_keys(True, True, enumerable_only=False):
                if o.attrs is None:
                    o.attrs = {}
                o.attrs[k] = o.attrs.get(k, 0) | F_NONCONFIG
            o.extensible = False
        return o

    @_def(O, "isSealed", 1)
    def _(this, args):
        o = _arg(args, 0)
        if not isinstance(o, JSObject):
            return True
        return not o.extensible and all(o.flags(k) & F_NONCONFIG for k in o.props)

    @_def(O, "preventExtensions", 1)
    def _(this, args):
        o = _arg(args, 0)
        if isinstance(o, JSObject):
            o.extensible = False
        return o

    @_def(O, "isExtensible", 1)
    def _(this, args):
        o = _arg(args, 0)
        return isinstance(o, JSObject) and o.extensible

    @_def(O, "getPrototypeOf", 1)
    def _(this, args):
        return to_object(_arg(args, 0)).proto

    @_def(O, "setPrototypeOf", 2)
    def _(this, args):
        o, p = _arg(args, 0), _arg(args, 1)
        if isinstance(o, JSObject) and (isinstance(p, JSObject) or p is None):
            o.proto = p
        return o

    @_def(O, "create", 2)
    def _(this, args):
        p = _arg(args, 0)
        if not (isinstance(p, JSObject) or p is None):
            throw_error("TypeError", f"Object prototype may only be an Object or null: {_js_expr_shown(p)}")
        o = JSObject(p)
        props = _arg(args, 1)
        if props is not UNDEF:
            props = to_object(props)
            for k in props.own_keys(True, True):
                js_define_property(o, k, props.get(k))
        return o

    @_def(O, "defineProperty", 3)
    def _(this, args):
        o = _arg(args, 0)
        if not isinstance(o, JSObject):
            throw_error("TypeError", "Object.defineProperty called on non-object")
        js_define_property(o, to_key(_arg(args, 1)), _arg(args, 2))
        return o

    @_def(O, "defineProperties", 2)
    def _(this, args):
        o, props = _arg(args, 0), to_object(_arg(args, 1))
        for k in props.own_keys(True, True):
            js_define_property(o, k, props.get(k))
        return o

    @_def(O, "getOwnPropertyNames", 1)
    def _(this, args):
        o = to_object(_arg(args, 0))
        return JSArray(o.own_keys(True, False, enumerable_only=False))

    @_def(O, "getOwnPropertySymbols", 1)
    def _(this, args):
        o = to_object(_arg(args, 0))
        return JSArray(o.own_keys(False, True, enumerable_only=False))

    @_def(O, "getOwnPropertyDescriptor", 2)
    def _(this, args):
        return js_get_descriptor(to_object(_arg(args, 0)), to_key(_arg(args, 1)))

    @_def(O, "getOwnPropertyDescriptors", 1)
    def _(this, args):
        o = to_object(_arg(args, 0))
        out = JSObject(R.ObjectProto)
        for k in o.own_keys(True, True, enumerable_only=False):
            out.set_own(k, js_get_descriptor(o, k))
        return out

    @_def(O, "fromEntries", 1)
    def _(this, args):
        o = JSObject(R.ObjectProto)
        for entry in js_iterate(_arg(args, 0)):
            o.set_own(to_key(get_member(entry, "0")), get_member(entry, "1"))
        return o

    @_def(O, "is", 2)
    def _(this, args):
        return same_value(_arg(args, 0), _arg(args, 1))

    @_def(O, "hasOwn", 2)
    def _(this, args):
        return to_object(_arg(args, 0)).has_own(to_key(_arg(args, 1)))

    @_def(O, "groupBy", 2)
    def _(this, args):
        out = JSObject(None)
        fn = _arg(args, 1)
        for i, v in enumerate(js_iterate(_arg(args, 0))):
            k = to_key(js_call(fn, UNDEF, [v, float(i)]))
            if not out.has_own(k):
                out.set_own(k, JSArray([]))
            out.get(k).items.append(v)
        return out


# ---------------------------------------------------------------------------- Function
def _init_function(R):
    P = R.FunctionProto

    def make_function(args, kind_prefix="function"):
        params = ",".join(to_string(a) for a in args[:-1])
        body = to_string(args[-1]) if args else ""
        src = f"({kind_prefix} anonymous({params}\n) {{\n{body}\n}})"
        try:
            prog = js_parse(src)
        except JSSyntaxError as e:
            throw_error("SyntaxError", e.message)
        scope = JSScope(None)
        scope.gobj = R.global_obj
        scope.has_this = True
        scope.this = R.global_obj
        return _EV.ev(prog.body[0].expr, scope)

    def call(this, args):
        return make_function(args)

    def construct(args, nt):
        return make_function(args)
    F = _make_ctor(R, "Function", call, construct, 1, P)
    P.define("name", "", F_NONENUM | F_READONLY)
    P.define("length", 0.0, F_NONENUM | F_READONLY)

    @_def(P, "call", 1)
    def _(this, args):
        return js_call(this, _arg(args, 0), list(args[1:]))

    @_def(P, "apply", 2)
    def _(this, args):
        arr = _arg(args, 1)
        if arr is None or arr is UNDEF:
            lst = []
        elif isinstance(arr, JSArray):
            lst = [UNDEF if v is HOLE else v for v in arr.items]
        elif isinstance(arr, JSObject):
            n = to_int(arr.get("length"))
            lst = [arr.get(str(i)) for i in range(n)]
        else:
            throw_error("TypeError", "CreateListFromArrayLike called on non-object")
        return js_call(this, _arg(args, 0), lst)

    @_def(P, "bind", 1)
    def _(this, args):
        if not is_callable(this):
            throw_error("TypeError", "Bind must be called on a function")
        return JSBound(this, _arg(args, 0), list(args[1:]))

    @_def(P, "toString")
    def _(this, args):
        if isinstance(this, JSFunction):
            return this.source_text()
        if is_callable(this):
            return f"function {to_string(this.get('name'))}() {{ [native code] }}"
        throw_error("TypeError", "Function.prototype.toString requires that 'this' be a Function")

    @_def(P, SYM_HAS_INSTANCE, 1)
    def _(this, args):
        return js_instanceof(_arg(args, 0), this) if not isinstance(this, JSNative) or this.instance_check else \
            _plain_instanceof(_arg(args, 0), this)
    R.default_has_instance = P.get(SYM_HAS_INSTANCE)


def _plain_instanceof(v, ctor):
    if not isinstance(v, JSObject) or not isinstance(ctor, JSObject):
        return False
    proto = ctor.get("prototype")
    o = v.proto
    while o is not None:
        if o is proto:
            return True
        o = o.proto
    return False


# ---------------------------------------------------------------------------- Symbol
def _init_symbol(R):
    P = R.SymbolProto
    registry = {}

    def call(this, args):
        d = _arg(args, 0)
        return JSSymbol(None if d is UNDEF else to_string(d))

    def construct(args, nt):
        throw_error("TypeError", "Symbol is not a constructor")
    S = _make_ctor(R, "Symbol", call, construct, 0, P)
    S.ctor = None
    for name, sym in (("iterator", SYM_ITERATOR), ("asyncIterator", SYM_ASYNC_ITERATOR),
                      ("hasInstance", SYM_HAS_INSTANCE), ("toPrimitive", SYM_TO_PRIMITIVE),
                      ("toStringTag", SYM_TO_STRING_TAG), ("species", SYM_SPECIES)):
        S.define(name, sym, F_FROZEN)

    @_def(S, "for", 1)
    def _(this, args):
        k = to_string(_arg(args, 0))
        if k not in registry:
            registry[k] = JSSymbol(k)
        return registry[k]

    @_def(S, "keyFor", 1)
    def _(this, args):
        s = _arg(args, 0)
        for k, v in registry.items():
            if v is s:
                return k
        return UNDEF

    def this_sym(this):
        if type(this) is JSSymbol:
            return this
        if isinstance(this, JSBox) and this.cls == "Symbol":
            return this.value
        throw_error("TypeError", "not a symbol")

    @_def(P, "toString")
    def _(this, args):
        return f"Symbol({this_sym(this).description or ''})"

    @_def(P, "valueOf")
    def _(this, args):
        return this_sym(this)

    @_getter(P, "description")
    def _(this, args):
        d = this_sym(this).description
        return UNDEF if d is None else d
    P.define(SYM_TO_STRING_TAG, "Symbol", F_NONENUM | F_READONLY)


# ----------------------------------------------------------------------------- Error
def _init_error(R):
    P = R.ErrorProto
    R.error_protos["Error"] = P

    def build(proto_default):
        def construct(args, nt):
            o = JSObject(_proto_from(nt, proto_default), "Error")
            msg = _arg(args, 0)
            if msg is not UNDEF:
                o.define("message", to_string(msg), F_HIDDEN)
            opts = _arg(args, 1)
            if isinstance(opts, JSObject) and opts.has("cause"):
                o.define("cause", opts.get("cause"), F_HIDDEN)
            name = to_string(o.get("name"))
            m = to_string(o.get("message"))
            o.define("stack", (f"{name}: {m}" if m else name) + "\n    at <anonymous>", F_HIDDEN)
            return o
        return construct

    def make(name, proto, parent_ctor=None):
        construct = build(proto)
        ctor = _make_ctor(R, name, lambda this, args: construct(args, ctor), construct, 1, proto)
        proto.define("name", name, F_HIDDEN)
        proto.define("message", "", F_HIDDEN)
        if parent_ctor is not None:
            ctor.proto = parent_ctor
        return ctor

    E = make("Error", P)

    @_def(P, "toString")
    def _(this, args):
        if not isinstance(this, JSObject):
            throw_error("TypeError", "Error.prototype.toString requires that 'this' be an Object")
        name = this.get("name")
        msg = this.get("message")
        name = "Error" if name is UNDEF else to_string(name)
        msg = "" if msg is UNDEF else to_string(msg)
        if not name:
            return msg
        return f"{name}: {msg}" if msg else name

    @_def(E, "captureStackTrace", 1)
    def _(this, args):
        o = _arg(args, 0)
        if isinstance(o, JSObject):
            o.define("stack", f"{to_string(o.get('name'))}: {to_string(o.get('message'))}\n    at <anonymous>", F_HIDDEN)
        return UNDEF
    E.define("stackTraceLimit", 10.0)

    for name in ("TypeError", "RangeError", "SyntaxError", "ReferenceError", "EvalError", "URIError"):
        proto = JSObject(P)
        R.error_protos[name] = proto
        make(name, proto, E)

    agg_proto = JSObject(P)
    R.error_protos["AggregateError"] = agg_proto

    def agg_construct(args, nt):
        o = JSObject(_proto_from(nt, agg_proto), "Error")
        msg = _arg(args, 1)
        if msg is not UNDEF:
            o.define("message", to_string(msg), F_HIDDEN)
        o.define("errors", JSArray(list(js_iterate(_arg(args, 0)))), F_HIDDEN)
        o.define("stack", f"AggregateError: {to_string(o.get('message'))}\n    at <anonymous>", F_HIDDEN)
        return o
    A = _make_ctor(R, "AggregateError", lambda this, args: agg_construct(args, A), agg_construct, 2, agg_proto)
    agg_proto.define("name", "AggregateError", F_HIDDEN)
    agg_proto.define("message", "", F_HIDDEN)
    A.proto = E


# --------------------------------------------------------------------------- Boolean
def _init_boolean(R):
    P = R.BooleanProto

    def call(this, args):
        return to_boolean(_arg(args, 0))

    def construct(args, nt):
        return JSBox(to_boolean(_arg(args, 0)), _proto_from(nt, P), "Boolean")
    _make_ctor(R, "Boolean", call, construct, 1, P)

    def this_bool(this):
        if type(this) is bool:
            return this
        if isinstance(this, JSBox) and this.cls == "Boolean":
            return this.value
        throw_error("TypeError", "Boolean.prototype.valueOf requires that 'this' be a Boolean")

    @_def(P, "toString")
    def _(this, args):
        return "true" if this_bool(this) else "false"

    @_def(P, "valueOf")
    def _(this, args):
        return this_bool(this)


# ---------------------------------------------------------------------------- Number
def _js_to_fixed(x, digits):
    if x != x:
        return "NaN"
    if abs(x) >= 1e21 or x in (_INF, -_INF):
        return _js_num_to_str(x)
    d = _jsdecimal.Decimal(x)
    q = d.quantize(_jsdecimal.Decimal(1).scaleb(-digits), rounding=_jsdecimal.ROUND_HALF_UP)
    s = format(q, "f")
    if s.startswith("-") and float(q) == 0:
        s = s[1:] if x == 0 or abs(x) < 0.5 * 10 ** (-digits) else s
    return s


def _js_to_precision(x, p):
    if x != x or x in (_INF, -_INF):
        return _js_num_to_str(x)
    if x == 0:
        return "0" + ("." + "0" * (p - 1) if p > 1 else "")
    sign = "-" if x < 0 else ""
    d = abs(_jsdecimal.Decimal(x))
    e = d.adjusted()
    q = d.scaleb(-e).quantize(_jsdecimal.Decimal(1).scaleb(-(p - 1)), rounding=_jsdecimal.ROUND_HALF_UP)
    if q >= 10:
        e += 1
        q = d.scaleb(-e).quantize(_jsdecimal.Decimal(1).scaleb(-(p - 1)), rounding=_jsdecimal.ROUND_HALF_UP)
    digits = format(q, "f").replace(".", "")
    if e < -6 or e >= p:
        m = digits[0] + ("." + digits[1:] if p > 1 else "")
        return f"{sign}{m}e{'+' if e >= 0 else '-'}{abs(e)}"
    if e >= 0:
        ip = digits[:e + 1]
        fp = digits[e + 1:]
        return sign + ip + ("." + fp if fp else "")
    return sign + "0." + "0" * (-e - 1) + digits


def _js_to_exponential(x, digits):
    if x != x or x in (_INF, -_INF):
        return _js_num_to_str(x)
    sign = "-" if x < 0 else ""
    d = abs(_jsdecimal.Decimal(x))
    if x == 0:
        e = 0
        mant = "0" * (digits or 0)
        return f"0{'.' + mant if digits else ''}e+0"
    if digits is None:
        r = repr(abs(x))
        s = _js_num_to_str(abs(x))
        # shortest digits
        mant, exp = ("%r" % abs(x)).lower(), 0
        dd = _jsdecimal.Decimal(repr(abs(x)))
        t = dd.as_tuple()
        ds = "".join(map(str, t.digits)).rstrip("0") or "0"
        e = dd.adjusted()
        m = ds[0] + ("." + ds[1:] if len(ds) > 1 else "")
        return f"{sign}{m}e{'+' if e >= 0 else '-'}{abs(e)}"
    e = d.adjusted()
    q = d.scaleb(-e).quantize(_jsdecimal.Decimal(1).scaleb(-digits), rounding=_jsdecimal.ROUND_HALF_UP)
    if q >= 10:
        e += 1
        q = d.scaleb(-e).quantize(_jsdecimal.Decimal(1).scaleb(-digits), rounding=_jsdecimal.ROUND_HALF_UP)
    s = format(q, "f")
    return f"{sign}{s}e{'+' if e >= 0 else '-'}{abs(e)}"


def _js_num_to_radix(x, radix):
    if x != x:
        return "NaN"
    if x in (_INF, -_INF):
        return "Infinity" if x > 0 else "-Infinity"
    chars = "0123456789abcdefghijklmnopqrstuvwxyz"
    sign = "-" if x < 0 else ""
    x = abs(x)
    ip = int(x)
    fp = x - ip
    out = ""
    if ip == 0:
        out = "0"
    while ip > 0:
        out = chars[ip % radix] + out
        ip //= radix
    if fp > 0:
        out += "."
        count = 0
        while fp > 0 and count < 52:
            fp *= radix
            digit = int(fp)
            out += chars[digit]
            fp -= digit
            count += 1
    return sign + out


def _init_number(R):
    P = R.NumberProto

    def call(this, args):
        if not args:
            return 0.0
        n = to_numeric(args[0])
        return float(n) if type(n) is JSBigInt else n

    def construct(args, nt):
        return JSBox(to_number(args[0]) if args else 0.0, _proto_from(nt, P), "Number")
    N = _make_ctor(R, "Number", call, construct, 1, P)
    for name, value in (("EPSILON", 2.220446049250313e-16), ("MAX_SAFE_INTEGER", 9007199254740991.0),
                        ("MIN_SAFE_INTEGER", -9007199254740991.0), ("MAX_VALUE", 1.7976931348623157e308),
                        ("MIN_VALUE", 5e-324), ("POSITIVE_INFINITY", _INF), ("NEGATIVE_INFINITY", -_INF),
                        ("NaN", _NAN)):
        N.define(name, value, F_FROZEN)

    @_def(N, "isInteger", 1)
    def _(this, args):
        v = _arg(args, 0)
        return type(v) in _NUM_TYPES and v == v and v not in (_INF, -_INF) and v == int(v)

    @_def(N, "isSafeInteger", 1)
    def _(this, args):
        v = _arg(args, 0)
        return type(v) in _NUM_TYPES and v == v and v not in (_INF, -_INF) and v == int(v) and abs(v) <= 9007199254740991

    @_def(N, "isFinite", 1)
    def _(this, args):
        v = _arg(args, 0)
        return type(v) in _NUM_TYPES and v == v and v not in (_INF, -_INF)

    @_def(N, "isNaN", 1)
    def _(this, args):
        v = _arg(args, 0)
        return type(v) in _NUM_TYPES and v != v

    @_def(P, "toString", 1)
    def _(this, args):
        x = _this_num(this, "Number.prototype.toString")
        r = _arg(args, 0)
        radix = 10 if r is UNDEF else to_int(r)
        if radix < 2 or radix > 36:
            throw_error("RangeError", "toString() radix must be between 2 and 36")
        return _js_num_to_str(x) if radix == 10 else _js_num_to_radix(x, radix)

    @_def(P, "toLocaleString")
    def _(this, args):
        x = _this_num(this, "Number.prototype.toLocaleString")
        return js_locale_number(x, _arg(args, 1))

    @_def(P, "valueOf")
    def _(this, args):
        return _this_num(this)

    @_def(P, "toFixed", 1)
    def _(this, args):
        x = _this_num(this, "Number.prototype.toFixed")
        d = to_int(_arg(args, 0)) if _arg(args, 0) is not UNDEF else 0
        if d < 0 or d > 100:
            throw_error("RangeError", "toFixed() digits argument must be between 0 and 100")
        return _js_to_fixed(x, d)

    @_def(P, "toPrecision", 1)
    def _(this, args):
        x = _this_num(this, "Number.prototype.toPrecision")
        if _arg(args, 0) is UNDEF:
            return _js_num_to_str(x)
        p = to_int(args[0])
        if p < 1 or p > 100:
            throw_error("RangeError", "toPrecision() argument must be between 1 and 100")
        return _js_to_precision(x, p)

    @_def(P, "toExponential", 1)
    def _(this, args):
        x = _this_num(this, "Number.prototype.toExponential")
        d = _arg(args, 0)
        digits = None if d is UNDEF else to_int(d)
        if digits is not None and x == x and x not in (_INF, -_INF) and not 0 <= digits <= 100:
            throw_error("RangeError", "toExponential() argument must be between 0 and 100")
        return _js_to_exponential(x, digits)


_JS_CURRENCY_SYMBOLS = {"USD": "$", "EUR": "€", "GBP": "£", "JPY": "¥", "INR": "₹", "CNY": "CN¥", "KRW": "₩",
                        "BDT": "BDT\u00a0", "CAD": "CA$", "AUD": "A$", "BRL": "R$", "MXN": "MX$", "CHF": "CHF\u00a0"}


def js_locale_number(x, options=UNDEF):
    """Number.prototype.toLocaleString / Intl.NumberFormat for en-US: grouping, fraction digits,
    style currency | percent, and useGrouping."""
    if x != x:
        return "NaN"
    if x in (_INF, -_INF):
        return "∞" if x > 0 else "-∞"
    opt = options if isinstance(options, JSObject) else None

    def get(name):
        v = opt.get(name) if opt is not None else UNDEF
        return None if v is UNDEF else v

    style = to_string(get("style")) if get("style") is not None else "decimal"
    currency = to_string(get("currency")).upper() if get("currency") is not None else ""
    min_f, max_f = (2, 2) if style == "currency" else (0, 0 if style == "percent" else 3)
    v = get("minimumFractionDigits")
    if v is not None:
        min_f = to_int(v)
        max_f = max(max_f, min_f)
    v = get("maximumFractionDigits")
    if v is not None:
        max_f = to_int(v)
        min_f = min(min_f, max_f)
    if style == "percent":
        x = x * 100
    s = _js_to_fixed(abs(x), max_f)
    if "." in s:
        ip, fp = s.split(".")
        fp = fp.rstrip("0")
        fp = fp + "0" * (min_f - len(fp)) if len(fp) < min_f else fp
    else:
        ip, fp = s, "0" * min_f
    grouping = get("useGrouping")
    ip = f"{int(ip):,}" if grouping is None or to_boolean(grouping) else ip
    out = ip + ("." + fp if fp else "")
    if style == "currency":
        out = _JS_CURRENCY_SYMBOLS.get(currency, currency + "\u00a0") + out
    elif style == "percent":
        out += "%"
    return ("-" if x < 0 and float(s) != 0 else "") + out


# ------------------------------------------------------------------------------ Math
def _init_math(R):
    M = JSObject(R.ObjectProto)
    R.globals["Math"] = M
    M.define(SYM_TO_STRING_TAG, "Math", F_NONENUM | F_READONLY)
    for name, value in (("PI", _jsmath.pi), ("E", _jsmath.e), ("LN2", _jsmath.log(2)), ("LN10", _jsmath.log(10)),
                        ("LOG2E", 1 / _jsmath.log(2)), ("LOG10E", 1 / _jsmath.log(10)),
                        ("SQRT2", _jsmath.sqrt(2)), ("SQRT1_2", _jsmath.sqrt(0.5))):
        M.define(name, value, F_FROZEN)

    def num1(fn, name):
        def native(this, args):
            x = to_number(_arg(args, 0))
            try:
                return float(fn(x))
            except (ValueError, OverflowError):
                return _NAN
        M.define(name, JSNative(name, native, 1), F_HIDDEN)

    def safe(fn, nan_on_domain=True):
        def g(x):
            if x != x:
                return _NAN
            return fn(x)
        return g

    num1(lambda x: x if x != x or x in (_INF, -_INF) else float(_jsmath.floor(x)), "floor")
    num1(lambda x: x if x != x or x in (_INF, -_INF) else (float(_jsmath.ceil(x)) if _jsmath.ceil(x) != 0 or x > 0 else -0.0), "ceil")
    num1(lambda x: x if x != x or x in (_INF, -_INF) else float(int(x)) if x != 0 and int(x) != 0 else (-0.0 if x < 0 or _jsmath.copysign(1, x) < 0 else 0.0), "trunc")
    num1(lambda x: abs(x), "abs")
    num1(lambda x: _NAN if x != x else (0.0 if x == 0 else (1.0 if x > 0 else -1.0)), "sign")
    num1(lambda x: _NAN if x < 0 else _jsmath.sqrt(x), "sqrt")
    num1(lambda x: _jsmath.copysign(abs(x) ** (1 / 3), x) if x == x and x not in (_INF, -_INF) else x, "cbrt")
    num1(lambda x: _INF if x == _INF else (0.0 if x == -_INF else _jsmath.exp(x)), "exp")
    num1(lambda x: _jsmath.expm1(x) if x != -_INF else -1.0, "expm1")
    num1(lambda x: _NAN if x < 0 else (-_INF if x == 0 else (_INF if x == _INF else _jsmath.log(x))), "log")
    num1(lambda x: _NAN if x < 0 else (-_INF if x == 0 else (_INF if x == _INF else _jsmath.log2(x))), "log2")
    num1(lambda x: _NAN if x < 0 else (-_INF if x == 0 else (_INF if x == _INF else _jsmath.log10(x))), "log10")
    num1(lambda x: _NAN if x < -1 else (-_INF if x == -1 else (_INF if x == _INF else _jsmath.log1p(x))), "log1p")
    for name in ("sin", "cos", "tan"):
        num1(lambda x, f=getattr(_jsmath, name): _NAN if x in (_INF, -_INF) else f(x), name)
    for name in ("asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh"):
        num1(getattr(_jsmath, name), name)
    num1(lambda x: _NAN if x < 1 else _jsmath.acosh(x), "acosh")
    num1(lambda x: _NAN if abs(x) > 1 else (_INF if x == 1 else (-_INF if x == -1 else _jsmath.atanh(x))), "atanh")

    def js_round(x):
        if x != x or x in (_INF, -_INF):
            return x
        r = _jsmath.floor(x)
        if x - r >= 0.5:
            r += 1
        if r == 0 and (x < 0 or _jsmath.copysign(1, x) < 0):
            return -0.0
        return float(r)
    num1(js_round, "round")

    def fround(x):
        import struct
        try:
            return struct.unpack("f", struct.pack("f", x))[0]
        except OverflowError:
            return _INF if x > 0 else -_INF
    num1(fround, "fround")
    num1(lambda x: float(32 - to_uint32(x).bit_length()), "clz32")

    @_def(M, "atan2", 2)
    def _(this, args):
        return _jsmath.atan2(to_number(_arg(args, 0)), to_number(_arg(args, 1)))

    @_def(M, "pow", 2)
    def _(this, args):
        return js_pow(_arg(args, 0), _arg(args, 1))

    @_def(M, "imul", 2)
    def _(this, args):
        return float(to_int32(float((to_int32(_arg(args, 0)) * to_int32(_arg(args, 1))) & 0xFFFFFFFF)))

    @_def(M, "random", 0)
    def _(this, args):
        return _jsrandom.random()

    @_def(M, "max", 2)
    def _(this, args):
        best = -_INF
        nan = False
        for a in args:
            n = to_number(a)
            if n != n:
                nan = True
            elif n > best or (n == 0 and best == 0 and _jsmath.copysign(1, best) < 0):
                best = n
        return _NAN if nan else best

    @_def(M, "min", 2)
    def _(this, args):
        best = _INF
        nan = False
        for a in args:
            n = to_number(a)
            if n != n:
                nan = True
            elif n < best or (n == 0 and best == 0 and _jsmath.copysign(1, n) < 0):
                best = n
        return _NAN if nan else best

    @_def(M, "hypot", 2)
    def _(this, args):
        nums = [to_number(a) for a in args]
        if any(n in (_INF, -_INF) for n in nums):
            return _INF
        if any(n != n for n in nums):
            return _NAN
        return _jsmath.hypot(*nums) if nums else 0.0


# --------------------------------------------------------------------------- globals
def _js_uri_encode(s, safe):
    out = []
    for ch in s:
        if ch.isascii() and (ch.isalnum() or ch in safe):
            out.append(ch)
        else:
            out.append("".join("%%%02X" % b for b in ch.encode("utf-8", "surrogatepass")))
    return "".join(out)


def _js_uri_decode(s, reserved):
    out = bytearray()
    i = 0
    res = []
    while i < len(s):
        c = s[i]
        if c == "%":
            try:
                b = int(s[i + 1:i + 3], 16)
            except ValueError:
                throw_error("URIError", "URI malformed")
            out.append(b)
            i += 3
            continue
        if out:
            try:
                res.append(out.decode("utf-8"))
            except UnicodeDecodeError:
                throw_error("URIError", "URI malformed")
            out = bytearray()
        res.append(c)
        i += 1
    if out:
        try:
            res.append(out.decode("utf-8"))
        except UnicodeDecodeError:
            throw_error("URIError", "URI malformed")
    text = "".join(res)
    if reserved:
        # keep reserved characters encoded, as decodeURI does
        for ch in reserved:
            text = text.replace(ch, "%%%02X" % ord(ch)) if False else text
    return text


def _init_globals(R):
    G = R.globals
    G["NaN"] = _NAN
    G["Infinity"] = _INF
    G["undefined"] = UNDEF

    def native(name, length=1):
        def deco(fn):
            G[name] = JSNative(name, fn, length)
            return fn
        return deco

    @native("parseInt", 2)
    def _(this, args):
        s = to_string(_arg(args, 0)).strip(_JS_WHITESPACE)
        radix = to_int32(_arg(args, 1))
        sign = 1
        if s[:1] in "+-" and s:
            sign = -1 if s[0] == "-" else 1
            s = s[1:]
        if radix == 0:
            radix = 10
            if s[:2].lower() == "0x":
                radix = 16
                s = s[2:]
        elif radix == 16 and s[:2].lower() == "0x":
            s = s[2:]
        if radix < 2 or radix > 36:
            return _NAN
        digits = "0123456789abcdefghijklmnopqrstuvwxyz"[:radix]
        end = 0
        while end < len(s) and s[end].lower() in digits:
            end += 1
        if end == 0:
            return _NAN
        return float(sign * int(s[:end], radix))

    @native("parseFloat", 1)
    def _(this, args):
        s = to_string(_arg(args, 0)).strip(_JS_WHITESPACE)
        m = _jsre.match(r"[+-]?(?:Infinity|\d+\.?\d*(?:[eE][+-]?\d+)?|\.\d+(?:[eE][+-]?\d+)?)", s)
        if not m:
            return _NAN
        t = m.group(0)
        if t.endswith(("Infinity",)):
            return -_INF if t.startswith("-") else _INF
        return float(t)

    @native("isNaN", 1)
    def _(this, args):
        n = to_number(_arg(args, 0))
        return n != n

    @native("isFinite", 1)
    def _(this, args):
        n = to_number(_arg(args, 0))
        return n == n and n not in (_INF, -_INF)

    @native("encodeURIComponent", 1)
    def _(this, args):
        return _js_uri_encode(to_string(_arg(args, 0)), "-_.!~*'()")

    @native("encodeURI", 1)
    def _(this, args):
        return _js_uri_encode(to_string(_arg(args, 0)), "-_.!~*'();/?:@&=+$,#")

    @native("decodeURIComponent", 1)
    def _(this, args):
        return _js_uri_decode(to_string(_arg(args, 0)), "")

    @native("decodeURI", 1)
    def _(this, args):
        return _js_uri_decode(to_string(_arg(args, 0)), ";/?:@&=+$,#")

    @native("btoa", 1)
    def _(this, args):
        s = to_string(_arg(args, 0))
        try:
            return _jsbase64.b64encode(s.encode("latin-1")).decode("ascii")
        except UnicodeEncodeError:
            throw_error("InvalidCharacterError", "Invalid character") if False else throw_error("Error", "Invalid character")

    @native("atob", 1)
    def _(this, args):
        s = to_string(_arg(args, 0)).strip()
        try:
            return _jsbase64.b64decode(s + "=" * (-len(s) % 4)).decode("latin-1")
        except Exception:
            throw_error("Error", "The string to be decoded is not correctly encoded.")

    @native("escape", 1)
    def _(this, args):
        out = []
        for ch in to_string(_arg(args, 0)):
            o = ord(ch)
            if ch.isascii() and (ch.isalnum() or ch in "@*_+-./"):
                out.append(ch)
            elif o < 256:
                out.append("%%%02X" % o)
            else:
                out.append("%%u%04X" % o)
        return "".join(out)

    @native("unescape", 1)
    def _(this, args):
        return _jsre.sub(r"%u([0-9a-fA-F]{4})|%([0-9a-fA-F]{2})",
                         lambda m: chr(int(m.group(1) or m.group(2), 16)), to_string(_arg(args, 0)))

    @native("structuredClone", 1)
    def _(this, args):
        return js_structured_clone(_arg(args, 0), {})


def js_structured_clone(v, seen):
    if not isinstance(v, JSObject):
        return v
    if id(v) in seen:
        return seen[id(v)]
    if v.is_callable:
        throw_error("Error", "DataCloneError: function could not be cloned")
    if isinstance(v, JSArray):
        out = JSArray([])
        seen[id(v)] = out
        out.items = [js_structured_clone(x, seen) if x is not HOLE else HOLE for x in v.items]
        return out
    if v.cls == "Date":
        return js_new_date_ms(v.time)
    if v.cls == "Map":
        out = js_new_map()
        seen[id(v)] = out
        for k, val in v.store.entries():
            out.store.set(js_structured_clone(k, seen), js_structured_clone(val, seen))
        return out
    if v.cls == "Set":
        out = js_new_set()
        seen[id(v)] = out
        for k, val in v.store.entries():
            out.store.set(js_structured_clone(k, seen), UNDEF)
        return out
    out = JSObject(_R.ObjectProto, "Error" if v.cls == "Error" else "Object")
    seen[id(v)] = out
    for k in v.own_keys(True, False):
        out.set_own(k, js_structured_clone(v.get(k), seen))
    return out


# =============================================================================== Array
def _rel_index(v, length, default):
    if v is UNDEF:
        return default
    n = to_integer(v)
    if n == _INF:
        return length
    if n == -_INF:
        return 0
    n = int(n)
    return max(length + n, 0) if n < 0 else min(n, length)


def _need_callable(fn, what=None):
    if not is_callable(fn):
        throw_error("TypeError", f"{js_inspect(fn) if not isinstance(fn, JSObject) else 'object'} is not a function")
    return fn


def _array_items(this):
    """The element list of an array or array-like object (a copy for non-arrays)."""
    if isinstance(this, JSArray):
        return this.items
    o = to_object(this)
    n = to_int(o.get("length"))
    n = max(0, min(n, 10_000_000))
    return [o.get(str(i)) if o.has(str(i)) else HOLE for i in range(n)]


def _need_array(this, what="Array.prototype method"):
    if not isinstance(this, JSArray):
        throw_error("TypeError", f"{what} called on a non-array")
    return this


def _sort_list(vals, cmp):
    defined = [v for v in vals if v is not UNDEF and v is not HOLE]
    undefs = sum(1 for v in vals if v is UNDEF)
    if cmp is UNDEF:
        defined.sort(key=lambda v: to_string(v))
    else:
        def compare(a, b):
            r = to_number(cmp.call(UNDEF, [a, b]))
            return -1 if r < 0 else (1 if r > 0 else 0)
        defined.sort(key=_jsfunctools.cmp_to_key(compare))
    return defined + [UNDEF] * undefs


_JOIN_ACTIVE = set()


def _init_array(R):
    P = R.ArrayProto

    def construct(args, nt):
        if len(args) == 1 and type(args[0]) in _NUM_TYPES:
            n = args[0]
            if n < 0 or n != int(n) or n > 4294967295:
                throw_error("RangeError", "Invalid array length")
            return JSArray([HOLE] * int(n), _proto_from(nt, P))
        return JSArray(list(args), _proto_from(nt, P))
    A = _make_ctor(R, "Array", lambda this, args: construct(args, R.globals["Array"]), construct, 1, P)

    @_def(A, "isArray", 1)
    def _(this, args):
        v = _arg(args, 0)
        return isinstance(v, JSArray) and v.cls == "Array"

    @_def(A, "of", 0)
    def _(this, args):
        return JSArray(list(args))

    @_def(A, "from", 1)
    def _(this, args):
        src, fn, this_arg = _arg(args, 0), _arg(args, 1), _arg(args, 2)
        if fn is not UNDEF:
            _need_callable(fn)
        if src is None or src is UNDEF:
            throw_error("TypeError", f"{_js_expr_shown(src)} is not iterable")
        has_iter = type(src) is str or (isinstance(src, JSObject) and is_callable(src.get(SYM_ITERATOR)))
        if has_iter:
            vals = list(js_iterate(src))
        else:
            o = to_object(src)
            n = max(0, to_int(o.get("length")))
            vals = [o.get(str(i)) for i in range(n)]
        if fn is not UNDEF:
            vals = [fn.call(this_arg, [v, float(i)]) for i, v in enumerate(vals)]
        return JSArray(vals)

    # -- mutators ---------------------------------------------------------------------------
    @_def(P, "push", 1)
    def _(this, args):
        a = _need_array(this, "Array.prototype.push")
        if a.frozen or not a.extensible:
            throw_error("TypeError", "Cannot add property " + str(len(a.items)) + ", object is not extensible")
        a.items.extend(args)
        return float(len(a.items))

    @_def(P, "pop")
    def _(this, args):
        a = _need_array(this)
        if a.frozen:
            throw_error("TypeError", "Cannot delete property '" + str(len(a.items) - 1) + "' of [object Array]")
        if not a.items:
            return UNDEF
        v = a.items.pop()
        return UNDEF if v is HOLE else v

    @_def(P, "shift")
    def _(this, args):
        a = _need_array(this)
        if a.frozen:
            throw_error("TypeError", "Cannot assign to read only property '0' of object '[object Array]'")
        if not a.items:
            return UNDEF
        v = a.items.pop(0)
        return UNDEF if v is HOLE else v

    @_def(P, "unshift", 1)
    def _(this, args):
        a = _need_array(this)
        if a.frozen:
            throw_error("TypeError", "Cannot add property " + str(len(a.items)) + ", object is not extensible")
        a.items[0:0] = list(args)
        return float(len(a.items))

    @_def(P, "splice", 2)
    def _(this, args):
        a = _need_array(this)
        n = len(a.items)
        start = _rel_index(_arg(args, 0), n, 0)
        if len(args) == 0:
            count = 0
        elif len(args) == 1:
            count = n - start
        else:
            count = max(0, min(to_int(args[1]) if to_integer(args[1]) not in (_INF, -_INF) else (n if args[1] > 0 else 0), n - start))
        if a.frozen:
            throw_error("TypeError", "Cannot add/remove sealed array elements")
        removed = a.items[start:start + count]
        a.items[start:start + count] = list(args[2:])
        return JSArray(removed)

    @_def(P, "reverse")
    def _(this, args):
        a = _need_array(this)
        a.items.reverse()
        return a

    @_def(P, "sort", 1)
    def _(this, args):
        a = _need_array(this)
        cmp = _arg(args, 0)
        if cmp is not UNDEF:
            _need_callable(cmp)
        if a.frozen:
            throw_error("TypeError", "Cannot assign to read only property '0' of object '[object Array]'")
        holes = sum(1 for v in a.items if v is HOLE)
        a.items[:] = _sort_list(a.items, cmp) + [HOLE] * holes
        return a

    @_def(P, "fill", 1)
    def _(this, args):
        a = _need_array(this)
        n = len(a.items)
        s, e = _rel_index(_arg(args, 1), n, 0), _rel_index(_arg(args, 2), n, n)
        for i in range(s, e):
            a.items[i] = _arg(args, 0)
        return a

    @_def(P, "copyWithin", 2)
    def _(this, args):
        a = _need_array(this)
        n = len(a.items)
        target, s, e = _rel_index(_arg(args, 0), n, 0), _rel_index(_arg(args, 1), n, 0), _rel_index(_arg(args, 2), n, n)
        chunk = a.items[s:e]
        for i, v in enumerate(chunk):
            if target + i < n:
                a.items[target + i] = v
        return a

    # -- accessors ------------------------------------------------------------------------------
    @_def(P, "slice", 2)
    def _(this, args):
        items = _array_items(this)
        n = len(items)
        return JSArray(items[_rel_index(_arg(args, 0), n, 0):_rel_index(_arg(args, 1), n, n)])

    @_def(P, "concat", 1)
    def _(this, args):
        out = list(_array_items(this))
        for a in args:
            if isinstance(a, JSArray) and a.cls == "Array":
                out.extend(a.items)
            else:
                out.append(a)
        return JSArray(out)

    @_def(P, "join", 1)
    def _(this, args):
        sep = "," if _arg(args, 0) is UNDEF else to_string(args[0])
        key = id(this)
        if key in _JOIN_ACTIVE:
            return ""
        _JOIN_ACTIVE.add(key)
        try:
            return sep.join("" if (v is HOLE or v is UNDEF or v is None) else to_string(v) for v in _array_items(this))
        finally:
            _JOIN_ACTIVE.discard(key)

    @_def(P, "toString")
    def _(this, args):
        j = get_member(this, "join")
        return js_call(j, this, []) if is_callable(j) else "[object Object]"

    @_def(P, "toLocaleString")
    def _(this, args):
        return ",".join("" if (v is HOLE or v is UNDEF or v is None) else to_string(js_call(get_member(v, "toLocaleString"), v, [])) for v in _array_items(this))

    @_def(P, "indexOf", 1)
    def _(this, args):
        items = _array_items(this)
        start = _rel_index(_arg(args, 1), len(items), 0)
        for i in range(start, len(items)):
            if items[i] is not HOLE and strict_equals(items[i], _arg(args, 0)):
                return float(i)
        return -1.0

    @_def(P, "lastIndexOf", 1)
    def _(this, args):
        items = _array_items(this)
        n = len(items)
        start = n - 1 if _arg(args, 1) is UNDEF else (to_int(args[1]) if to_integer(args[1]) >= 0 else n + to_int(args[1]))
        for i in range(min(start, n - 1), -1, -1):
            if items[i] is not HOLE and strict_equals(items[i], _arg(args, 0)):
                return float(i)
        return -1.0

    @_def(P, "includes", 1)
    def _(this, args):
        items = _array_items(this)
        start = _rel_index(_arg(args, 1), len(items), 0)
        target = _arg(args, 0)
        return any(same_value_zero(UNDEF if v is HOLE else v, target) for v in items[start:])

    @_def(P, "at", 1)
    def _(this, args):
        items = _array_items(this)
        i = to_int(_arg(args, 0))
        if i < 0:
            i += len(items)
        if 0 <= i < len(items):
            return UNDEF if items[i] is HOLE else items[i]
        return UNDEF

    # -- iteration with callbacks ---------------------------------------------------------------------
    def each(name, body, length=1):
        def native(this, args):
            fn = _need_callable(_arg(args, 0))
            return body(this, fn, _arg(args, 1))
        R.ArrayProto.define(name, JSNative(name, native, length), F_HIDDEN)

    def run(this, fn, this_arg, visit):
        """Call fn for every present element; `visit(i, v, result)` may return a value to stop early."""
        items = _array_items(this)
        n = len(items)
        for i in range(n):
            if i >= len(items):
                break
            v = items[i]
            if v is HOLE:
                continue
            r = fn.call(this_arg, [v, float(i), this])
            out = visit(i, v, r)
            if out is not MISSING:
                return out
        return MISSING

    def forEach(this, fn, ta):
        run(this, fn, ta, lambda i, v, r: MISSING)
        return UNDEF
    each("forEach", forEach)

    def map_(this, fn, ta):
        items = _array_items(this)
        out = [HOLE] * len(items)

        def visit(i, v, r):
            out[i] = r
            return MISSING
        run(this, fn, ta, visit)
        return JSArray(out)
    each("map", map_)

    def filter_(this, fn, ta):
        out = []

        def visit(i, v, r):
            if to_boolean(r):
                out.append(v)
            return MISSING
        run(this, fn, ta, visit)
        return JSArray(out)
    each("filter", filter_)

    def some(this, fn, ta):
        r = run(this, fn, ta, lambda i, v, r: True if to_boolean(r) else MISSING)
        return r is True
    each("some", some)

    def every(this, fn, ta):
        r = run(this, fn, ta, lambda i, v, r: False if not to_boolean(r) else MISSING)
        return r is not False
    each("every", every)

    def find_generic(name, from_end, want_index):
        def native(this, args):
            fn = _need_callable(_arg(args, 0))
            items = _array_items(this)
            rng = range(len(items) - 1, -1, -1) if from_end else range(len(items))
            for i in rng:
                v = UNDEF if items[i] is HOLE else items[i]
                if to_boolean(fn.call(_arg(args, 1), [v, float(i), this])):
                    return float(i) if want_index else v
            return -1.0 if want_index else UNDEF
        P.define(name, JSNative(name, native, 1), F_HIDDEN)
    find_generic("find", False, False)
    find_generic("findIndex", False, True)
    find_generic("findLast", True, False)
    find_generic("findLastIndex", True, True)

    def reducer(name, right):
        def native(this, args):
            fn = _need_callable(_arg(args, 0))
            items = _array_items(this)
            idx = [i for i, v in enumerate(items) if v is not HOLE]
            if right:
                idx.reverse()
            if len(args) >= 2:
                acc = args[1]
            else:
                if not idx:
                    throw_error("TypeError", "Reduce of empty array with no initial value")
                acc = items[idx.pop(0)]
            for i in idx:
                if i >= len(items):
                    continue
                acc = fn.call(UNDEF, [acc, items[i], float(i), this])
            return acc
        P.define(name, JSNative(name, native, 1), F_HIDDEN)
    reducer("reduce", False)
    reducer("reduceRight", True)

    @_def(P, "flat", 0)
    def _(this, args):
        depth = 1 if _arg(args, 0) is UNDEF else to_integer(args[0])

        def flat(items, d):
            out = []
            for v in items:
                if v is HOLE:
                    continue
                if isinstance(v, JSArray) and d >= 1:
                    out.extend(flat(v.items, d - 1))
                else:
                    out.append(v)
            return out
        return JSArray(flat(_array_items(this), depth))

    @_def(P, "flatMap", 1)
    def _(this, args):
        fn = _need_callable(_arg(args, 0))
        out = []
        for i, v in enumerate(_array_items(this)):
            if v is HOLE:
                continue
            r = fn.call(_arg(args, 1), [v, float(i), this])
            if isinstance(r, JSArray):
                out.extend(x for x in r.items if x is not HOLE)
            else:
                out.append(r)
        return JSArray(out)

    # -- ES2023 copies --------------------------------------------------------------------------------------
    @_def(P, "toSorted", 1)
    def _(this, args):
        cmp = _arg(args, 0)
        if cmp is not UNDEF:
            _need_callable(cmp)
        return JSArray(_sort_list([UNDEF if v is HOLE else v for v in _array_items(this)], cmp))

    @_def(P, "toReversed")
    def _(this, args):
        return JSArray([UNDEF if v is HOLE else v for v in reversed(_array_items(this))])

    @_def(P, "toSpliced", 2)
    def _(this, args):
        items = [UNDEF if v is HOLE else v for v in _array_items(this)]
        n = len(items)
        start = _rel_index(_arg(args, 0), n, 0)
        count = n - start if len(args) < 2 else max(0, min(to_int(args[1]), n - start))
        return JSArray(items[:start] + list(args[2:]) + items[start + count:])

    @_def(P, "with", 2)
    def _(this, args):
        items = [UNDEF if v is HOLE else v for v in _array_items(this)]
        i = to_int(_arg(args, 0))
        if i < 0:
            i += len(items)
        if not 0 <= i < len(items):
            throw_error("RangeError", "Invalid index : " + to_string(_arg(args, 0)))
        items[i] = _arg(args, 1)
        return JSArray(items)

    # -- iterators ------------------------------------------------------------------------------------------------
    def live(this, kind):
        i = 0
        while True:
            n = len(this.items) if isinstance(this, JSArray) else to_int(get_member(this, "length"))
            if i >= n:
                return
            v = this.items[i] if isinstance(this, JSArray) else get_member(this, str(i))
            v = UNDEF if v is HOLE else v
            if kind == "values":
                yield v
            elif kind == "keys":
                yield float(i)
            else:
                yield JSArray([float(i), v])
            i += 1

    for kind in ("keys", "values", "entries"):
        def native(this, args, kind=kind):
            return js_make_iterator(live(this, kind), R.ArrayIteratorProto)
        P.define(kind, JSNative(kind, native, 0), F_HIDDEN)
    R._array_iter = P.props["values"]
    P.define(SYM_ITERATOR, R._array_iter, F_HIDDEN)


def _init_iterators(R):
    IP = R.IteratorProto

    @_def(IP, SYM_ITERATOR)
    def _(this, args):
        return this

    R.ArrayIteratorProto = JSObject(IP)
    R.ArrayIteratorProto.define(SYM_TO_STRING_TAG, "Array Iterator", F_NONENUM | F_READONLY)
    R.MapIteratorProto = JSObject(IP)
    R.MapIteratorProto.define(SYM_TO_STRING_TAG, "Map Iterator", F_NONENUM | F_READONLY)
    R.SetIteratorProto = JSObject(IP)
    R.SetIteratorProto.define(SYM_TO_STRING_TAG, "Set Iterator", F_NONENUM | F_READONLY)
    R.StringIteratorProto = JSObject(IP)
    R.StringIteratorProto.define(SYM_TO_STRING_TAG, "String Iterator", F_NONENUM | F_READONLY)

    # generators
    G = R.GeneratorProto
    G.define(SYM_TO_STRING_TAG, "Generator", F_NONENUM | F_READONLY)

    def resume(this, mode, value):
        if not isinstance(this, JSGenerator):
            throw_error("TypeError", "next method called on incompatible receiver")
        kind, v = this.coro.resume(mode, value)
        return js_iter_result(v, kind == "return")

    @_def(G, "next", 1)
    def _(this, args):
        return resume(this, "next", _arg(args, 0))

    @_def(G, "return", 1)
    def _(this, args):
        return resume(this, "return", _arg(args, 0))

    @_def(G, "throw", 1)
    def _(this, args):
        return resume(this, "throw", _arg(args, 0))


# =============================================================================== String
def _this_str(this, name):
    if this is None or this is UNDEF:
        throw_error("TypeError", f"String.prototype.{name} called on null or undefined")
    return this if type(this) is str else to_string(this)


def _locale_key(s):
    import unicodedata
    base = "".join(c for c in unicodedata.normalize("NFD", s) if not unicodedata.combining(c))
    return (base.casefold(), s.casefold(), tuple(0 if c.islower() else 1 for c in s))


def _expand_replacement(template, match, groups, pos, whole, named=None):
    out, i, n = [], 0, len(template)
    while i < n:
        c = template[i]
        if c == "$" and i + 1 < n:
            d = template[i + 1]
            if d == "$":
                out.append("$")
                i += 2
                continue
            if d == "&":
                out.append(match)
                i += 2
                continue
            if d == "`":
                out.append(whole[:pos])
                i += 2
                continue
            if d == "'":
                out.append(whole[pos + len(match):])
                i += 2
                continue
            if d.isdigit():
                two = template[i + 1:i + 3]
                if len(two) == 2 and two.isdigit() and 1 <= int(two) <= len(groups):
                    g = groups[int(two) - 1]
                    out.append("" if g is None or g is UNDEF else g)
                    i += 3
                    continue
                if 1 <= int(d) <= len(groups):
                    g = groups[int(d) - 1]
                    out.append("" if g is None or g is UNDEF else g)
                    i += 2
                    continue
            if d == "<" and named is not None:
                j = template.find(">", i + 2)
                if j != -1:
                    v = named.get(template[i + 2:j])
                    out.append("" if v is None or v is UNDEF else v)
                    i = j + 1
                    continue
        out.append(c)
        i += 1
    return "".join(out)


def _init_string(R):
    P = R.StringProto

    def call(this, args):
        if not args:
            return ""
        v = args[0]
        if type(v) is JSSymbol:
            return f"Symbol({v.description or ''})"
        return to_string(v)

    def construct(args, nt):
        return JSBox(to_string(args[0]) if args else "", _proto_from(nt, P), "String")
    S = _make_ctor(R, "String", call, construct, 1, P)

    @_def(S, "fromCharCode", 1)
    def _(this, args):
        s = "".join(chr(int(to_uint32(a)) & 0xFFFF) for a in args)
        try:
            return s.encode("utf-16", "surrogatepass").decode("utf-16")
        except UnicodeDecodeError:
            return s

    @_def(S, "fromCodePoint", 1)
    def _(this, args):
        out = []
        for a in args:
            n = to_number(a)
            if n != n or n in (_INF, -_INF) or n != int(n) or n < 0 or n > 0x10FFFF:
                throw_error("RangeError", f"Invalid code point {to_string(a)}")
            out.append(chr(int(n)))
        return "".join(out)

    @_def(S, "raw", 1)
    def _(this, args):
        strings = get_member(args[0], "raw")
        n = to_int(get_member(strings, "length"))
        out = []
        for i in range(n):
            out.append(to_string(get_member(strings, str(i))))
            if i + 1 < n and i + 1 < len(args):
                out.append(to_string(args[i + 1]))
        return "".join(out)

    def this_value(this):
        if type(this) is str:
            return this
        if isinstance(this, JSBox) and this.cls == "String":
            return this.value
        throw_error("TypeError", "String.prototype.valueOf requires that 'this' be a String")

    @_def(P, "toString")
    def _(this, args):
        return this_value(this)

    @_def(P, "valueOf")
    def _(this, args):
        return this_value(this)

    @_def(P, "charAt", 1)
    def _(this, args):
        s = _this_str(this, "charAt")
        i = to_integer(_arg(args, 0))
        return s[int(i)] if 0 <= i < len(s) else ""

    @_def(P, "charCodeAt", 1)
    def _(this, args):
        s = _this_str(this, "charCodeAt")
        i = to_integer(_arg(args, 0))
        return float(ord(s[int(i)])) if 0 <= i < len(s) else _NAN

    @_def(P, "codePointAt", 1)
    def _(this, args):
        s = _this_str(this, "codePointAt")
        i = to_integer(_arg(args, 0))
        return float(ord(s[int(i)])) if 0 <= i < len(s) else UNDEF

    @_def(P, "at", 1)
    def _(this, args):
        s = _this_str(this, "at")
        i = to_int(_arg(args, 0))
        if i < 0:
            i += len(s)
        return s[i] if 0 <= i < len(s) else UNDEF

    @_def(P, "indexOf", 1)
    def _(this, args):
        s = _this_str(this, "indexOf")
        start = min(max(to_int(_arg(args, 1)), 0), len(s)) if _arg(args, 1) is not UNDEF else 0
        return float(s.find(to_string(_arg(args, 0)), start))

    @_def(P, "lastIndexOf", 1)
    def _(this, args):
        s = _this_str(this, "lastIndexOf")
        sub = to_string(_arg(args, 0))
        pos = to_number(_arg(args, 1))
        end = len(s) if pos != pos else min(max(to_int(pos), 0), len(s))
        return float(s.rfind(sub, 0, end + len(sub)))

    @_def(P, "includes", 1)
    def _(this, args):
        s = _this_str(this, "includes")
        a = _arg(args, 0)
        if isinstance(a, JSObject) and a.cls == "RegExp":
            throw_error("TypeError", "First argument to String.prototype.includes must not be a regular expression")
        start = max(to_int(_arg(args, 1)), 0) if _arg(args, 1) is not UNDEF else 0
        return to_string(a) in s[start:]

    @_def(P, "startsWith", 1)
    def _(this, args):
        s = _this_str(this, "startsWith")
        a = _arg(args, 0)
        if isinstance(a, JSObject) and a.cls == "RegExp":
            throw_error("TypeError", "First argument to String.prototype.startsWith must not be a regular expression")
        start = max(to_int(_arg(args, 1)), 0) if _arg(args, 1) is not UNDEF else 0
        return s.startswith(to_string(a), start)

    @_def(P, "endsWith", 1)
    def _(this, args):
        s = _this_str(this, "endsWith")
        a = _arg(args, 0)
        if isinstance(a, JSObject) and a.cls == "RegExp":
            throw_error("TypeError", "First argument to String.prototype.endsWith must not be a regular expression")
        end = len(s) if _arg(args, 1) is UNDEF else min(max(to_int(args[1]), 0), len(s))
        return s[:end].endswith(to_string(a))

    @_def(P, "slice", 2)
    def _(this, args):
        s = _this_str(this, "slice")
        n = len(s)
        return s[_rel_index(_arg(args, 0), n, 0):_rel_index(_arg(args, 1), n, n)]

    @_def(P, "substring", 2)
    def _(this, args):
        s = _this_str(this, "substring")
        n = len(s)

        def clamp(v, d):
            if v is UNDEF:
                return d
            x = to_integer(v)
            return n if x == _INF else (0 if x == -_INF else min(max(int(x), 0), n))
        a, b = clamp(_arg(args, 0), 0), clamp(_arg(args, 1), n)
        if a > b:
            a, b = b, a
        return s[a:b]

    @_def(P, "substr", 2)
    def _(this, args):
        s = _this_str(this, "substr")
        n = len(s)
        start = _rel_index(_arg(args, 0), n, 0)
        length = n - start if _arg(args, 1) is UNDEF else max(0, min(to_int(args[1]), n - start))
        return s[start:start + length]

    for name, fn in (("toUpperCase", str.upper), ("toLowerCase", str.lower),
                     ("toLocaleUpperCase", str.upper), ("toLocaleLowerCase", str.lower)):
        P.define(name, JSNative(name, lambda this, args, fn=fn, name=name: fn(_this_str(this, name)), 0), F_HIDDEN)
    for name, fn in (("trim", lambda s: s.strip(_JS_WHITESPACE)), ("trimStart", lambda s: s.lstrip(_JS_WHITESPACE)),
                     ("trimEnd", lambda s: s.rstrip(_JS_WHITESPACE))):
        P.define(name, JSNative(name, lambda this, args, fn=fn, name=name: fn(_this_str(this, name)), 0), F_HIDDEN)
    P.define("trimLeft", P.props["trimStart"], F_HIDDEN)
    P.define("trimRight", P.props["trimEnd"], F_HIDDEN)

    def pad(name, at_start):
        def native(this, args):
            s = _this_str(this, name)
            target = to_int(_arg(args, 0))
            fill = " " if _arg(args, 1) is UNDEF else to_string(args[1])
            if target <= len(s) or fill == "":
                return s
            if target > _MAX_STRING:
                throw_error("RangeError", "Invalid string length")
            need = target - len(s)
            padding = (fill * (need // len(fill) + 1))[:need]
            return padding + s if at_start else s + padding
        P.define(name, JSNative(name, native, 2), F_HIDDEN)
    pad("padStart", True)
    pad("padEnd", False)

    @_def(P, "repeat", 1)
    def _(this, args):
        s = _this_str(this, "repeat")
        n = to_integer(_arg(args, 0))
        if n < 0 or n == _INF:
            throw_error("RangeError", f"Invalid count value: {to_string(_arg(args, 0))}")
        if s and len(s) * n > _MAX_STRING:
            throw_error("RangeError", "Invalid string length")
        return s * int(n) if s else ""

    @_def(P, "concat", 1)
    def _(this, args):
        return _this_str(this, "concat") + "".join(to_string(a) for a in args)

    @_def(P, "localeCompare", 1)
    def _(this, args):
        a, b = _this_str(this, "localeCompare"), to_string(_arg(args, 0))
        ka, kb = _locale_key(a), _locale_key(b)
        return -1.0 if ka < kb else (1.0 if ka > kb else 0.0)

    @_def(P, "normalize", 0)
    def _(this, args):
        import unicodedata
        form = "NFC" if _arg(args, 0) is UNDEF else to_string(args[0])
        if form not in ("NFC", "NFD", "NFKC", "NFKD"):
            throw_error("RangeError", f"The normalization form should be one of NFC, NFD, NFKC, NFKD.")
        return unicodedata.normalize(form, _this_str(this, "normalize"))

    @_def(P, "split", 2)
    def _(this, args):
        s = _this_str(this, "split")
        sep, limit = _arg(args, 0), _arg(args, 1)
        lim = 4294967295 if limit is UNDEF else to_uint32(limit)
        if lim == 0:
            return JSArray([])
        if sep is UNDEF:
            return JSArray([s])
        if isinstance(sep, JSRegExp):
            return JSArray(js_regexp_split(sep, s, lim))
        sep = to_string(sep)
        if sep == "":
            return JSArray(list(s)[:lim])
        return JSArray(s.split(sep)[:lim])

    def replace_impl(this, args, all_, name):
        s = _this_str(this, name)
        pat, rep = _arg(args, 0), _arg(args, 1)
        if isinstance(pat, JSRegExp):
            if all_ and "g" not in pat.rflags:
                throw_error("TypeError", "replaceAll must be called with a global RegExp")
            return js_regexp_replace(pat, s, rep)
        pat = to_string(pat)
        out, pos, start = [], 0, 0
        while True:
            i = s.find(pat, start)
            if i == -1:
                break
            out.append(s[pos:i])
            if is_callable(rep):
                out.append(to_string(rep.call(UNDEF, [pat, float(i), s])))
            else:
                out.append(_expand_replacement(to_string(rep), pat, [], i, s))
            pos = i + len(pat)
            start = pos if pat else pos + 1
            if not all_ or start > len(s):
                break
        out.append(s[pos:])
        return "".join(out)

    @_def(P, "replace", 2)
    def _(this, args):
        return replace_impl(this, args, False, "replace")

    @_def(P, "replaceAll", 2)
    def _(this, args):
        return replace_impl(this, args, True, "replaceAll")

    @_def(P, "match", 1)
    def _(this, args):
        s = _this_str(this, "match")
        rx = _arg(args, 0)
        if not isinstance(rx, JSRegExp):
            rx = R.new_regexp(_js_regex_escape_if_plain(rx), "")
        return js_regexp_match(rx, s)

    @_def(P, "matchAll", 1)
    def _(this, args):
        s = _this_str(this, "matchAll")
        rx = _arg(args, 0)
        if isinstance(rx, JSRegExp):
            if "g" not in rx.rflags:
                throw_error("TypeError", "String.prototype.matchAll called with a non-global RegExp argument")
        else:
            rx = R.new_regexp(_js_regex_escape_if_plain(rx), "g")
        return js_regexp_match_all(rx, s)

    @_def(P, "search", 1)
    def _(this, args):
        s = _this_str(this, "search")
        rx = _arg(args, 0)
        if not isinstance(rx, JSRegExp):
            rx = R.new_regexp(_js_regex_escape_if_plain(rx), "")
        m = rx.compiled.search(s)
        return float(m.start()) if m else -1.0

    @_def(P, SYM_ITERATOR)
    def _(this, args):
        s = _this_str(this, "[Symbol.iterator]")
        return js_make_iterator(iter(s), R.StringIteratorProto)

    for tag in ("anchor", "big", "bold"):
        pass


def _js_regex_escape_if_plain(v):
    """String.prototype.match("a.b") treats the string as a regex pattern; undefined -> empty pattern."""
    return "(?:)" if v is UNDEF else to_string(v)


# ============================================================================ Map / Set
class _JSStore:
    """Insertion-ordered key/value store with SameValueZero keys; tolerates changes during iteration."""
    _TOMB = object()

    def __init__(self):
        self.index, self.keys, self.vals, self.live = {}, [], [], 0

    @staticmethod
    def norm(k):
        t = type(k)
        if t is JSBigInt:
            return ("big", int(k))
        if t is float or t is int:
            return ("n", 0.0 if k == 0 else k) if k == k else ("nan",)
        if t is str:
            return ("s", k)
        if t is bool:
            return ("b", k)
        if k is None:
            return ("null",)
        if k is UNDEF:
            return ("undef",)
        return ("o", id(k))

    def set(self, k, v):
        nk = self.norm(k)
        i = self.index.get(nk)
        if i is not None:
            self.vals[i] = v
            return
        if type(k) in _NUM_TYPES and k == 0:
            k = 0.0
        self.index[nk] = len(self.keys)
        self.keys.append(k)
        self.vals.append(v)
        self.live += 1

    def get(self, k):
        i = self.index.get(self.norm(k))
        return UNDEF if i is None else self.vals[i]

    def has(self, k):
        return self.norm(k) in self.index

    def delete(self, k):
        i = self.index.pop(self.norm(k), None)
        if i is None:
            return False
        self.keys[i] = self._TOMB
        self.vals[i] = None
        self.live -= 1
        return True

    def clear(self):
        self.index, self.keys, self.vals, self.live = {}, [], [], 0

    def entries(self):
        i = 0
        while i < len(self.keys):
            k = self.keys[i]
            if k is not self._TOMB:
                yield k, self.vals[i]
            i += 1


class JSCollection(JSObject):
    def __init__(self, proto, cls):
        super().__init__(proto, cls)
        self.store = _JSStore()


def js_new_map():
    return JSCollection(_R.MapProto, "Map")


def js_new_set():
    return JSCollection(_R.SetProto, "Set")


def _init_collections(R):
    def this_coll(this, cls, name):
        if not isinstance(this, JSCollection) or this.cls != cls:
            throw_error("TypeError", f"Method {name} called on incompatible receiver {_js_expr_shown(this)}")
        return this

    # ---- Map ---------------------------------------------------------------------------------
    MP = R.MapProto = JSObject(R.ObjectProto)

    def map_construct(args, nt):
        m = JSCollection(_proto_from(nt, MP), "Map")
        src = _arg(args, 0)
        if src is not UNDEF and src is not None:
            adder = m.get("set")
            for entry in js_iterate(src):
                if not isinstance(entry, JSObject):
                    throw_error("TypeError", f"Iterator value {_js_expr_shown(entry)} is not an entry object")
                js_call(adder, m, [entry.get("0"), entry.get("1")])
        return m

    def not_callable(name):
        def f(this, args):
            throw_error("TypeError", f"Constructor {name} requires 'new'")
        return f
    M = _make_ctor(R, "Map", not_callable("Map"), map_construct, 0, MP)

    @_def(MP, "get", 1)
    def _(this, args):
        return this_coll(this, "Map", "Map.prototype.get").store.get(_arg(args, 0))

    @_def(MP, "set", 2)
    def _(this, args):
        this_coll(this, "Map", "Map.prototype.set").store.set(_arg(args, 0), _arg(args, 1))
        return this

    @_def(MP, "has", 1)
    def _(this, args):
        return this_coll(this, "Map", "Map.prototype.has").store.has(_arg(args, 0))

    @_def(MP, "delete", 1)
    def _(this, args):
        return this_coll(this, "Map", "Map.prototype.delete").store.delete(_arg(args, 0))

    @_def(MP, "clear")
    def _(this, args):
        this_coll(this, "Map", "Map.prototype.clear").store.clear()
        return UNDEF

    @_getter(MP, "size")
    def _(this, args):
        return float(this_coll(this, "Map", "get Map.prototype.size").store.live)

    @_def(MP, "forEach", 1)
    def _(this, args):
        fn = _need_callable(_arg(args, 0))
        for k, v in this_coll(this, "Map", "Map.prototype.forEach").store.entries():
            fn.call(_arg(args, 1), [v, k, this])
        return UNDEF

    def map_iter(kind):
        def native(this, args):
            m = this_coll(this, "Map", f"Map.prototype.{kind}")

            def gen():
                for k, v in m.store.entries():
                    yield k if kind == "keys" else (v if kind == "values" else JSArray([k, v]))
            return js_make_iterator(gen(), R.MapIteratorProto)
        return native
    for kind in ("keys", "values", "entries"):
        MP.define(kind, JSNative(kind, map_iter(kind), 0), F_HIDDEN)
    MP.define(SYM_ITERATOR, MP.props["entries"], F_HIDDEN)
    MP.define(SYM_TO_STRING_TAG, "Map", F_NONENUM | F_READONLY)

    @_def(M, "groupBy", 2)
    def _(this, args):
        out = js_new_map()
        fn = _arg(args, 1)
        for i, v in enumerate(js_iterate(_arg(args, 0))):
            k = js_call(fn, UNDEF, [v, float(i)])
            if not out.store.has(k):
                out.store.set(k, JSArray([]))
            out.store.get(k).items.append(v)
        return out

    # ---- Set ---------------------------------------------------------------------------------
    SP = R.SetProto = JSObject(R.ObjectProto)

    def set_construct(args, nt):
        s = JSCollection(_proto_from(nt, SP), "Set")
        src = _arg(args, 0)
        if src is not UNDEF and src is not None:
            adder = s.get("add")
            for v in js_iterate(src):
                js_call(adder, s, [v])
        return s
    _make_ctor(R, "Set", not_callable("Set"), set_construct, 0, SP)

    @_def(SP, "add", 1)
    def _(this, args):
        this_coll(this, "Set", "Set.prototype.add").store.set(_arg(args, 0), UNDEF)
        return this

    @_def(SP, "has", 1)
    def _(this, args):
        return this_coll(this, "Set", "Set.prototype.has").store.has(_arg(args, 0))

    @_def(SP, "delete", 1)
    def _(this, args):
        return this_coll(this, "Set", "Set.prototype.delete").store.delete(_arg(args, 0))

    @_def(SP, "clear")
    def _(this, args):
        this_coll(this, "Set", "Set.prototype.clear").store.clear()
        return UNDEF

    @_getter(SP, "size")
    def _(this, args):
        return float(this_coll(this, "Set", "get Set.prototype.size").store.live)

    @_def(SP, "forEach", 1)
    def _(this, args):
        fn = _need_callable(_arg(args, 0))
        for k, _v in this_coll(this, "Set", "Set.prototype.forEach").store.entries():
            fn.call(_arg(args, 1), [k, k, this])
        return UNDEF

    def set_iter(kind):
        def native(this, args):
            s = this_coll(this, "Set", f"Set.prototype.{kind}")

            def gen():
                for k, _v in s.store.entries():
                    yield JSArray([k, k]) if kind == "entries" else k
            return js_make_iterator(gen(), R.SetIteratorProto)
        return native
    for kind in ("values", "entries"):
        SP.define(kind, JSNative(kind, set_iter(kind), 0), F_HIDDEN)
    SP.define("keys", SP.props["values"], F_HIDDEN)
    SP.define(SYM_ITERATOR, SP.props["values"], F_HIDDEN)
    SP.define(SYM_TO_STRING_TAG, "Set", F_NONENUM | F_READONLY)

    def other_keys(v):
        if isinstance(v, JSCollection):
            return [k for k, _ in v.store.entries()]
        return list(js_iterate(js_call(get_member(v, "keys"), v, [])))

    def set_op(name, fn):
        def native(this, args):
            s = this_coll(this, "Set", f"Set.prototype.{name}")
            other = other_keys(_arg(args, 0))
            return fn(s, other)
        SP.define(name, JSNative(name, native, 1), F_HIDDEN)

    def from_keys(keys):
        out = js_new_set()
        for k in keys:
            out.store.set(k, UNDEF)
        return out
    mine = lambda s: [k for k, _ in s.store.entries()]
    set_op("union", lambda s, o: from_keys(mine(s) + o))
    set_op("intersection", lambda s, o: from_keys([k for k in mine(s) if any(same_value_zero(k, x) for x in o)]))
    set_op("difference", lambda s, o: from_keys([k for k in mine(s) if not any(same_value_zero(k, x) for x in o)]))
    set_op("symmetricDifference", lambda s, o: from_keys(
        [k for k in mine(s) if not any(same_value_zero(k, x) for x in o)] + [x for x in o if not s.store.has(x)]))
    set_op("isSubsetOf", lambda s, o: all(any(same_value_zero(k, x) for x in o) for k in mine(s)))
    set_op("isSupersetOf", lambda s, o: all(s.store.has(x) for x in o))
    set_op("isDisjointFrom", lambda s, o: not any(s.store.has(x) for x in o))

    # ---- WeakMap / WeakSet / WeakRef ---------------------------------------------------------------
    def weak(name, is_map):
        proto = JSObject(R.ObjectProto)

        def check_key(k):
            if not isinstance(k, JSObject):
                throw_error("TypeError", f"Invalid value used {'as weak map key' if is_map else 'in weak set'}")
            return k

        def construct(args, nt):
            o = JSCollection(_proto_from(nt, proto), name)
            src = _arg(args, 0)
            if src is not UNDEF and src is not None:
                for e in js_iterate(src):
                    if is_map:
                        o.store.set(check_key(get_member(e, "0")), get_member(e, "1"))
                    else:
                        o.store.set(check_key(e), UNDEF)
            return o
        _make_ctor(R, name, not_callable(name), construct, 0, proto)
        proto.define(SYM_TO_STRING_TAG, name, F_NONENUM | F_READONLY)
        if is_map:
            proto.define("get", JSNative("get", lambda this, args: this_coll(this, name, name).store.get(_arg(args, 0)), 1), F_HIDDEN)
            proto.define("set", JSNative("set", lambda this, args: (this_coll(this, name, name).store.set(check_key(_arg(args, 0)), _arg(args, 1)), this)[1], 2), F_HIDDEN)
        else:
            proto.define("add", JSNative("add", lambda this, args: (this_coll(this, name, name).store.set(check_key(_arg(args, 0)), UNDEF), this)[1], 1), F_HIDDEN)
        proto.define("has", JSNative("has", lambda this, args: this_coll(this, name, name).store.has(_arg(args, 0)), 1), F_HIDDEN)
        proto.define("delete", JSNative("delete", lambda this, args: this_coll(this, name, name).store.delete(_arg(args, 0)), 1), F_HIDDEN)
    weak("WeakMap", True)
    weak("WeakSet", False)

    wr_proto = JSObject(R.ObjectProto)

    def wr_construct(args, nt):
        o = JSObject(_proto_from(nt, wr_proto), "WeakRef")
        o.target = _arg(args, 0)
        return o
    _make_ctor(R, "WeakRef", not_callable("WeakRef"), wr_construct, 1, wr_proto)
    wr_proto.define("deref", JSNative("deref", lambda this, args: this.target, 0), F_HIDDEN)
    fr_proto = JSObject(R.ObjectProto)
    _make_ctor(R, "FinalizationRegistry", not_callable("FinalizationRegistry"),
               lambda args, nt: JSObject(_proto_from(nt, fr_proto), "FinalizationRegistry"), 1, fr_proto)
    fr_proto.define("register", JSNative("register", lambda this, args: UNDEF, 2), F_HIDDEN)
    fr_proto.define("unregister", JSNative("unregister", lambda this, args: False, 1), F_HIDDEN)


# =================================================================================== event loop
class _JSLoop:
    def __init__(self):
        self.micro = _jsdeque()
        self.timers = []              # heap of (due_ms, seq, id)
        self.timer_info = {}          # id -> [fn, args, interval_ms or None]
        self.seq = 0
        self.next_id = 1
        self.skew = 0.0               # virtual time added when timers are fast-forwarded
        self.unhandled = []
        self.on_error = None          # callback(kind, value) for uncaught errors

    def now(self):
        return _jstime.time() * 1000.0 + self.skew

    def mono(self):
        return _jstime.perf_counter() * 1000.0 + self.skew

    def reset(self):
        self.micro.clear()
        self.timers.clear()
        self.timer_info.clear()
        self.unhandled.clear()

    def enqueue(self, fn):
        self.micro.append(fn)

    def report(self, kind, value):
        if self.on_error is not None:
            self.on_error(kind, value)

    def run_microtasks(self):
        while self.micro:
            fn = self.micro.popleft()
            try:
                fn()
            except JSThrow as e:
                self.report("uncaught", e.value)
        if self.unhandled:
            pending, self.unhandled = self.unhandled, []
            for p in pending:
                if not p.handled:
                    self.report("unhandledrejection", p.value)

    def add_timer(self, fn, delay, args, repeat, immediate=False):
        delay = max(float(delay) if delay == delay else 0.0, 0.0)
        if not immediate:
            delay = max(delay, 1.0)                 # like Node/browsers, setTimeout(fn, 0) waits at least 1 ms
        tid = self.next_id
        self.next_id += 1
        self.seq += 1
        self.timer_info[tid] = [fn, args, delay if repeat else None]
        _jsheapq.heappush(self.timers, (self.now() + delay, self.seq, tid))
        return tid

    def clear_timer(self, tid):
        self.timer_info.pop(tid, None)

    def has_pending(self):
        return any(t[2] in self.timer_info for t in self.timers)

    def _run_one(self, due, tid):
        info = self.timer_info.get(tid)
        if info is None:
            return
        fn, args, interval = info
        if interval is None:
            del self.timer_info[tid]
        else:
            self.seq += 1
            _jsheapq.heappush(self.timers, (max(due, self.now()) + max(interval, 1.0), self.seq, tid))
        try:
            fn.call(UNDEF, list(args))
        except JSThrow as e:
            self.report("uncaught", e.value)
        self.run_microtasks()

    def tick(self):
        """Run the timers that are due (real time). Returns True if anything ran."""
        ran = False
        self.run_microtasks()
        while self.timers:
            due, seq, tid = self.timers[0]
            if tid not in self.timer_info:
                _jsheapq.heappop(self.timers)
                continue
            if due > self.now():
                break
            _jsheapq.heappop(self.timers)
            self._run_one(due, tid)
            ran = True
        return ran

    def run_until_idle(self, max_ms=10000.0, max_tasks=200000):
        """Run everything, fast-forwarding virtual time instead of sleeping. Intervals stop at max_ms."""
        start = self.now()
        self.run_microtasks()
        count = 0
        while self.timers and count < max_tasks:
            due, seq, tid = _jsheapq.heappop(self.timers)
            if tid not in self.timer_info:
                continue
            if due - start > max_ms:
                _jsheapq.heappush(self.timers, (due, seq, tid))
                break
            if due > self.now():
                self.skew += due - self.now()
            self._run_one(due, tid)
            count += 1


_LOOP = _JSLoop()


# ====================================================================================== Promise
class JSPromise(JSObject):
    def __init__(self, proto=None):
        super().__init__(_R.PromiseProto if proto is None else proto, "Promise")
        self.state = "pending"
        self.value = UNDEF
        self.reactions = []
        self.handled = False


def _p_settle(p, state, value):
    if p.state != "pending":
        return
    p.state, p.value = state, value
    reactions, p.reactions = p.reactions, []
    for r in reactions:
        _LOOP.enqueue(lambda r=r: r(state, value))
    if state == "rejected" and not p.handled:
        _LOOP.unhandled.append(p)


def _p_native(fn, length=1):
    return JSNative("", lambda this, args: (fn(_arg(args, 0)), UNDEF)[1], length)


def _p_resolvers(p):
    done = [False]

    def resolve(value):
        if done[0]:
            return
        done[0] = True
        _p_resolve_inner(p, value)

    def reject(reason):
        if done[0]:
            return
        done[0] = True
        _p_settle(p, "rejected", reason)
    return resolve, reject


def _p_resolve_inner(p, value):
    if value is p:
        _p_settle(p, "rejected", make_error("TypeError", "Chaining cycle detected for promise #<Promise>"))
        return
    if isinstance(value, JSObject):
        try:
            then = value.get("then")
        except JSThrow as e:
            _p_settle(p, "rejected", e.value)
            return
        if is_callable(then):
            def job():
                res, rej = _p_resolvers(p)
                try:
                    then.call(value, [_p_native(res), _p_native(rej)])
                except JSThrow as e:
                    rej(e.value)
            _LOOP.enqueue(job)
            return
    _p_settle(p, "fulfilled", value)


def js_promise_resolve_value(value):
    """PromiseResolve(%Promise%, value)."""
    if isinstance(value, JSPromise) and value.proto is _R.PromiseProto:
        return value
    p = JSPromise()
    _p_resolvers(p)[0](value)
    return p


def js_promise_reject_value(reason):
    p = JSPromise()
    _p_settle(p, "rejected", reason)
    return p


def js_promise_then(p, on_fulfilled=None, on_rejected=None):
    """promise.then(...) with JS callables (or None); returns the derived promise."""
    result = JSPromise()
    resolve, reject = _p_resolvers(result)

    def reaction(state, value):
        handler = on_fulfilled if state == "fulfilled" else on_rejected
        if handler is None:
            (resolve if state == "fulfilled" else reject)(value)
            return
        try:
            r = handler.call(UNDEF, [value])
        except JSThrow as e:
            reject(e.value)
            return
        resolve(r)
    _p_subscribe(p, reaction)
    return result


def _p_subscribe(p, reaction):
    if p.state == "pending":
        p.reactions.append(reaction)
    else:
        _LOOP.enqueue(lambda: reaction(p.state, p.value))
    p.handled = True


def js_then_native(p, on_ok, on_err):
    """Subscribe Python callbacks without creating a derived promise."""
    def reaction(state, value):
        (on_ok if state == "fulfilled" else on_err)(value)
    _p_subscribe(p, reaction)


def js_async_start(body):
    p = JSPromise()
    resolve, reject = _p_resolvers(p)
    coro = JSCoroutine(body)

    def step(mode, value):
        try:
            kind, v = coro.resume(mode, value)
        except JSThrow as e:
            reject(e.value)
            return
        except RecursionError:
            reject(make_error("RangeError", "Maximum call stack size exceeded"))
            return
        if kind == "return":
            resolve(v)
        else:                                       # an `await`
            try:
                pr = js_promise_resolve_value(v)
            except JSThrow as e:
                step("throw", e.value)
                return
            js_then_native(pr, lambda x: step("next", x), lambda r: step("throw", r))
    step("next", UNDEF)
    return p


def js_await(value):
    coro = js_current_coroutine()
    if coro is None:
        throw_error("SyntaxError", "await is only valid in async functions")
    return coro.suspend("await", value)


def _init_promise(R):
    P = R.PromiseProto = JSObject(R.ObjectProto)

    def construct(args, nt):
        executor = _arg(args, 0)
        if not is_callable(executor):
            throw_error("TypeError", f"Promise resolver {_js_expr_shown(executor)} is not a function")
        p = JSPromise(_proto_from(nt, P))
        resolve, reject = _p_resolvers(p)
        try:
            executor.call(UNDEF, [_p_native(resolve), _p_native(reject)])
        except JSThrow as e:
            reject(e.value)
        return p

    def call(this, args):
        throw_error("TypeError", "Promise constructor cannot be invoked without 'new'")
    PC = _make_ctor(R, "Promise", call, construct, 1, P)
    P.define(SYM_TO_STRING_TAG, "Promise", F_NONENUM | F_READONLY)

    def this_promise(this):
        if not isinstance(this, JSPromise):
            throw_error("TypeError", "Method Promise.prototype.then called on incompatible receiver " + _js_expr_shown(this))
        return this

    @_def(P, "then", 2)
    def _(this, args):
        p = this_promise(this)
        f, r = _arg(args, 0), _arg(args, 1)
        return js_promise_then(p, f if is_callable(f) else None, r if is_callable(r) else None)

    @_def(P, "catch", 1)
    def _(this, args):
        return js_call(get_member(this, "then"), this, [UNDEF, _arg(args, 0)])

    @_def(P, "finally", 1)
    def _(this, args):
        on_finally = _arg(args, 0)
        if not is_callable(on_finally):
            return js_call(get_member(this, "then"), this, [on_finally, on_finally])

        def then_finally(this_, a):
            value = _arg(a, 0)
            result = on_finally.call(UNDEF, [])
            return js_promise_then(js_promise_resolve_value(result), JSNative("", lambda t, x: value, 0), None)

        def catch_finally(this_, a):
            reason = _arg(a, 0)
            result = on_finally.call(UNDEF, [])

            def thrower(t, x):
                raise JSThrow(reason)
            return js_promise_then(js_promise_resolve_value(result), JSNative("", thrower, 0), None)
        return js_call(get_member(this, "then"), this, [JSNative("", then_finally, 1), JSNative("", catch_finally, 1)])

    @_def(PC, "resolve", 1)
    def _(this, args):
        return js_promise_resolve_value(_arg(args, 0))

    @_def(PC, "reject", 1)
    def _(this, args):
        return js_promise_reject_value(_arg(args, 0))

    @_def(PC, "withResolvers", 0)
    def _(this, args):
        p = JSPromise()
        resolve, reject = _p_resolvers(p)
        o = JSObject(R.ObjectProto)
        o.props["promise"] = p
        o.props["resolve"] = _p_native(resolve)
        o.props["reject"] = _p_native(reject)
        return o

    def combinator(name, setup):
        def native(this, args):
            result = JSPromise()
            resolve, reject = _p_resolvers(result)
            try:
                items = list(js_iterate(_arg(args, 0)))
            except JSThrow as e:
                reject(e.value)
                return result
            setup(items, resolve, reject)
            return result
        PC.define(name, JSNative(name, native, 1), F_HIDDEN)

    def sub(item, on_ok, on_err):
        pr = js_promise_resolve_value(item)
        js_promise_then(pr, JSNative("", lambda t, a: (on_ok(_arg(a, 0)), UNDEF)[1], 1),
                        JSNative("", lambda t, a: (on_err(_arg(a, 0)), UNDEF)[1], 1))

    def all_setup(items, resolve, reject):
        n = len(items)
        out = [UNDEF] * n
        left = [n]
        if n == 0:
            resolve(JSArray([]))
        for i, item in enumerate(items):
            def ok(v, i=i):
                out[i] = v
                left[0] -= 1
                if left[0] == 0:
                    resolve(JSArray(out))
            sub(item, ok, reject)
    combinator("all", all_setup)

    def settled_setup(items, resolve, reject):
        n = len(items)
        out = [UNDEF] * n
        left = [n]
        if n == 0:
            resolve(JSArray([]))
        for i, item in enumerate(items):
            def done(entry, i=i):
                out[i] = entry
                left[0] -= 1
                if left[0] == 0:
                    resolve(JSArray(out))
            sub(item, lambda v, done=done: done(js_obj(status="fulfilled", value=v)),
                lambda r, done=done: done(js_obj(status="rejected", reason=r)))
    combinator("allSettled", settled_setup)

    def race_setup(items, resolve, reject):
        for item in items:
            sub(item, resolve, reject)
    combinator("race", race_setup)

    def any_setup(items, resolve, reject):
        n = len(items)
        errors = [UNDEF] * n
        left = [n]

        def fail():
            err = make_error("AggregateError", "All promises were rejected")
            err.define("errors", JSArray(errors), F_HIDDEN)
            reject(err)
        if n == 0:
            fail()
        for i, item in enumerate(items):
            def bad(r, i=i):
                errors[i] = r
                left[0] -= 1
                if left[0] == 0:
                    fail()
            sub(item, resolve, bad)
    combinator("any", any_setup)

    G = R.globals

    def timer_native(name, repeat):
        def native(this, args):
            fn = _arg(args, 0)
            if not is_callable(fn):
                throw_error("TypeError", 'The "callback" argument must be of type function.')
            delay = to_number(_arg(args, 1))
            return float(_LOOP.add_timer(fn, 0.0 if delay != delay else delay, list(args[2:]), repeat))
        G[name] = JSNative(name, native, 2)
    timer_native("setTimeout", False)
    timer_native("setInterval", True)

    def clear(this, args):
        v = _arg(args, 0)
        if type(v) in _NUM_TYPES:
            _LOOP.clear_timer(int(v))
        return UNDEF
    for name in ("clearTimeout", "clearInterval", "clearImmediate", "cancelAnimationFrame"):
        G[name] = JSNative(name, clear, 1)

    def set_immediate(this, args):
        fn = _arg(args, 0)
        return float(_LOOP.add_timer(fn, 0.0, list(args[1:]), False, immediate=True))
    G["setImmediate"] = JSNative("setImmediate", set_immediate, 1)

    def raf(this, args):
        fn = _arg(args, 0)
        wrapper = JSNative("", lambda t, a: fn.call(UNDEF, [_LOOP.mono()]), 0)
        return float(_LOOP.add_timer(wrapper, 16.0, [], False))
    G["requestAnimationFrame"] = JSNative("requestAnimationFrame", raf, 1)

    def queue_microtask(this, args):
        fn = _arg(args, 0)
        if not is_callable(fn):
            throw_error("TypeError", 'The "callback" argument must be of type function.')
        _LOOP.enqueue(lambda: fn.call(UNDEF, []))
        return UNDEF
    G["queueMicrotask"] = JSNative("queueMicrotask", queue_microtask, 1)

    perf = JSObject(R.ObjectProto)
    perf.define("now", JSNative("now", lambda this, args: _LOOP.mono() - _PERF_ORIGIN, 0), F_HIDDEN)
    G["performance"] = perf


_PERF_ORIGIN = _jstime.perf_counter() * 1000.0


# ================================================================================== JSON
def _json_quote(s):
    return _jsjson.dumps(s, ensure_ascii=False)


def js_json_stringify(value, replacer=UNDEF, space=UNDEF):
    indent = ""
    if isinstance(space, JSBox):
        space = space.value
    if type(space) in _NUM_TYPES:
        indent = " " * max(0, min(10, to_int(space)))
    elif type(space) is str:
        indent = space[:10]
    replacer_fn = replacer if is_callable(replacer) else None
    allow = None
    if isinstance(replacer, JSArray):
        allow = []
        for v in replacer.items:
            if isinstance(v, JSBox):
                v = v.value
            if type(v) in (str, float, int) and not isinstance(v, bool):
                k = to_key(v)
                if k not in allow:
                    allow.append(k)
    stack = []

    def ser(holder, key, value, cur):
        if isinstance(value, JSObject):
            tj = value.get("toJSON")
            if is_callable(tj):
                value = tj.call(value, [key])
        if replacer_fn is not None:
            value = replacer_fn.call(holder, [key, value])
        if isinstance(value, JSBox):
            if value.cls == "Number":
                value = to_number(value)
            elif value.cls == "String":
                value = to_string(value)
            elif value.cls == "Boolean":
                value = value.value
        if value is None:
            return "null"
        if value is True:
            return "true"
        if value is False:
            return "false"
        t = type(value)
        if t is str:
            return _json_quote(value)
        if t is JSBigInt:
            throw_error("TypeError", "Do not know how to serialize a BigInt")
        if t is float or t is int:
            return _js_num_to_str(float(value)) if value == value and value not in (_INF, -_INF) else "null"
        if value is UNDEF or t is JSSymbol:
            return None
        if isinstance(value, JSObject):
            if value.is_callable:
                return None
            if id(value) in stack:
                throw_error("TypeError", "Converting circular structure to JSON\n    --> starting at object with constructor 'Object'\n    --- property '" + str(key) + "' closes the circle")
            stack.append(id(value))
            inner = cur + indent
            try:
                if isinstance(value, JSArray) and value.cls == "Array":
                    parts = []
                    for i, v in enumerate(value.items):
                        s = ser(value, str(i), UNDEF if v is HOLE else v, inner)
                        parts.append("null" if s is None else s)
                    if not parts:
                        return "[]"
                    if indent:
                        return "[\n" + inner + (",\n" + inner).join(parts) + "\n" + cur + "]"
                    return "[" + ",".join(parts) + "]"
                keys = allow if allow is not None else value.own_keys(True, False)
                parts = []
                for k in keys:
                    if allow is not None and not value.has(k):
                        continue
                    s = ser(value, k, value.get(k), inner)
                    if s is None:
                        continue
                    parts.append(_json_quote(k) + (": " if indent else ":") + s)
                if not parts:
                    return "{}"
                if indent:
                    return "{\n" + inner + (",\n" + inner).join(parts) + "\n" + cur + "}"
                return "{" + ",".join(parts) + "}"
            finally:
                stack.pop()
        return None
    wrapper = JSObject(_R.ObjectProto)
    wrapper.props[""] = value
    r = ser(wrapper, "", value, "")
    return UNDEF if r is None else r


def js_json_parse(text, reviver=UNDEF):
    def conv(v):
        if isinstance(v, list):
            return JSArray([conv(x) for x in v])
        return v

    def hook(pairs):
        o = JSObject(_R.ObjectProto)
        for k, v in pairs:
            o.set_own(k, conv(v))
        return o

    def bad_constant(name):
        raise ValueError("bad constant " + name)
    try:
        parsed = _jsjson.loads(text, object_pairs_hook=hook, parse_int=float, parse_float=float,
                               parse_constant=bad_constant)
    except _jsjson.JSONDecodeError as e:
        if e.pos >= len(text.rstrip()) and ("Expecting" in e.msg or "Unterminated" in e.msg):
            throw_error("SyntaxError", "Unexpected end of JSON input")
        ch = text[e.pos] if e.pos < len(text) else ""
        shown = text if len(text) <= 40 else text[:37] + "..."
        if ch in ('"', "'") or not ch:
            throw_error("SyntaxError", f"Unexpected token '{ch}', \"{shown}\" is not valid JSON")
        throw_error("SyntaxError", f"Unexpected token '{ch}', \"{shown}\" is not valid JSON")
    except ValueError:
        throw_error("SyntaxError", "Unexpected token in JSON")
    except RecursionError:
        throw_error("RangeError", "Maximum call stack size exceeded")
    result = conv(parsed)
    if is_callable(reviver):
        def walk(holder, key):
            val = holder.get(key)
            if isinstance(val, JSObject):
                for k in val.own_keys(True, False):
                    nv = walk(val, k)
                    if nv is UNDEF:
                        val.delete_own(k)
                    else:
                        val.set_own(k, nv)
            return reviver.call(holder, [key, val])
        root = JSObject(_R.ObjectProto)
        root.props[""] = result
        return walk(root, "")
    return result


def _init_json(R):
    J = JSObject(R.ObjectProto)
    R.globals["JSON"] = J
    J.define(SYM_TO_STRING_TAG, "JSON", F_NONENUM | F_READONLY)

    @_def(J, "stringify", 3)
    def _(this, args):
        return js_json_stringify(_arg(args, 0), _arg(args, 1), _arg(args, 2))

    @_def(J, "parse", 2)
    def _(this, args):
        return js_json_parse(to_string(_arg(args, 0)), _arg(args, 1))


# =============================================================================== RegExp
_JS_SPACE_CHARS = " \\t\\n\\r\\f\\v\\u00a0\\u1680\\u2000-\\u200a\\u2028\\u2029\\u202f\\u205f\\u3000\\ufeff"
_JS_WORD = "A-Za-z0-9_"


def _js_regex_translate(src, flags):
    out = []
    i, n = 0, len(src)
    in_class = False
    dot_all = "s" in flags
    multiline = "m" in flags
    unicode_mode = "u" in flags or "v" in flags
    while i < n:
        c = src[i]
        if c == "\\":
            i += 1
            if i >= n:
                raise JSSyntaxError("\\ at end of pattern")
            d = src[i]
            if d == "d":
                out.append("0-9" if in_class else "[0-9]")
            elif d == "D":
                out.append("\\D" if in_class else "[^0-9]")
            elif d == "w":
                out.append(_JS_WORD if in_class else f"[{_JS_WORD}]")
            elif d == "W":
                out.append("\\W" if in_class else f"[^{_JS_WORD}]")
            elif d == "s":
                out.append(_JS_SPACE_CHARS if in_class else f"[{_JS_SPACE_CHARS}]")
            elif d == "S":
                out.append("\\S" if in_class else f"[^{_JS_SPACE_CHARS}]")
            elif d == "b" and not in_class:
                out.append(f"(?:(?<=[{_JS_WORD}])(?![{_JS_WORD}])|(?<![{_JS_WORD}])(?=[{_JS_WORD}]))")
            elif d == "b":
                out.append("\\x08")
            elif d == "B" and not in_class:
                out.append(f"(?:(?<=[{_JS_WORD}])(?=[{_JS_WORD}])|(?<![{_JS_WORD}])(?![{_JS_WORD}]))")
            elif d == "v":
                out.append("\\x0b")
            elif d == "0" and not (i + 1 < n and src[i + 1].isdigit()):
                out.append("\\x00")
            elif d == "c" and i + 1 < n and src[i + 1].isalpha():
                out.append("\\x%02x" % (ord(src[i + 1]) % 32))
                i += 1
            elif d == "u" and i + 1 < n and src[i + 1] == "{":
                j = src.index("}", i)
                out.append("\\U%08x" % int(src[i + 2:j], 16))
                i = j
            elif d == "u" and i + 4 < n + 0 and _jsre.fullmatch(r"[0-9a-fA-F]{4}", src[i + 1:i + 5] or ""):
                out.append("\\u" + src[i + 1:i + 5])
                i += 4
            elif d == "x" and _jsre.fullmatch(r"[0-9a-fA-F]{2}", src[i + 1:i + 3] or ""):
                out.append("\\x" + src[i + 1:i + 3])
                i += 2
            elif d == "k" and i + 1 < n and src[i + 1] == "<":
                j = src.index(">", i)
                out.append(f"(?P={src[i + 2:j]})")
                i = j
            elif d in "pP" and unicode_mode:
                if not (i + 1 < n and src[i + 1] == "{" and "}" in src[i:]):
                    raise JSSyntaxError("Invalid regular expression: Invalid property name")
                j = src.index("}", i)
                out.append(_unicode_property_class(src[i + 2:j], d == "P", in_class))
                i = j
            elif d.isdigit():
                j = i
                while j < n and src[j].isdigit():
                    j += 1
                out.append(f"(?:\\{src[i:j]})" if not in_class else "\\" + src[i:j])
                i = j - 1
            elif d in "nrtf":
                out.append("\\" + d)
            elif d.isalpha():
                out.append(d)                              # identity escape, e.g. \q -> q
            else:
                out.append("\\" + d)
            i += 1
            continue
        if in_class:
            if c == "]":
                in_class = False
                out.append("]")
            elif c == "[":
                out.append("\\[")
            else:
                out.append(c)
            i += 1
            continue
        if c == "[":
            if src[i:i + 3] == "[^]":
                out.append("[\\s\\S]")
                i += 3
                continue
            if src[i:i + 2] == "[]":
                out.append("(?!)")
                i += 2
                continue
            in_class = True
            out.append("[")
            if src[i + 1:i + 2] == "^":
                out.append("^")
                i += 1
            i += 1
            continue
        if c == "(" and src[i + 1:i + 3] == "?<" and src[i + 3:i + 4] not in ("=", "!"):
            out.append("(?P<")
            i += 3
            continue
        if c == ".":
            out.append("[\\s\\S]" if dot_all else "[^\\n\\r\\u2028\\u2029]")
        elif c == "$" and not multiline:
            out.append("\\Z")
        elif c == "$":
            out.append("(?=[\\n\\r\\u2028\\u2029]|\\Z)")
        elif c == "^" and multiline:
            out.append("(?:(?<=[\\n\\r\\u2028\\u2029])|\\A)")
        else:
            out.append(c)
        i += 1
    return "".join(out)


class JSRegExp(JSObject):
    def __init__(self, source, flags, proto=None):
        super().__init__(_R.RegExpProto if proto is None else proto, "RegExp")
        for f in flags:
            if f not in "dgimsuvy" or flags.count(f) > 1:
                throw_error("SyntaxError", f"Invalid flags supplied to RegExp constructor '{flags}'")
        self.source = source
        self.rflags = "".join(sorted(flags, key="dgimsuvy".index))
        reflags = 0
        if "i" in flags:
            reflags |= _jsre.IGNORECASE
        try:
            self.compiled = _jsre.compile(_js_regex_translate(source, flags), reflags)
        except (_jsre.error, JSSyntaxError) as e:
            msg = e.message if isinstance(e, JSSyntaxError) else str(e)
            throw_error("SyntaxError", f"Invalid regular expression: /{source}/{flags}: {msg}")
        self.define("lastIndex", 0.0, F_NONENUM | F_NONCONFIG)
        self.group_names = list(self.compiled.groupindex)


def _rx_match_to_array(rx, m, s):
    items = [m.group(0)] + [UNDEF if g is None else g for g in m.groups()]
    arr = JSArray(items)
    arr.props["index"] = float(m.start())
    arr.props["input"] = s
    if rx.group_names:
        groups = JSObject(None)
        for name in rx.group_names:
            g = m.group(name)
            groups.props[name] = UNDEF if g is None else g
        arr.props["groups"] = groups
    else:
        arr.props["groups"] = UNDEF
    if "d" in rx.rflags:
        ind = JSArray([JSArray([float(m.start(i)), float(m.end(i))]) if m.start(i) >= 0 else UNDEF
                       for i in range(len(m.groups()) + 1)])
        if rx.group_names:
            ig = JSObject(None)
            for name in rx.group_names:
                ig.props[name] = JSArray([float(m.start(name)), float(m.end(name))]) if m.start(name) >= 0 else UNDEF
            ind.props["groups"] = ig
        else:
            ind.props["groups"] = UNDEF
        arr.props["indices"] = ind
    return arr


def js_regexp_exec_raw(rx, s):
    glob = "g" in rx.rflags or "y" in rx.rflags
    last = 0
    if glob:
        li = to_integer(rx.get("lastIndex"))
        last = 0 if li != li else int(li)
        if last > len(s) or last < 0:
            rx.put("lastIndex", 0.0)
            return None
    m = rx.compiled.match(s, last) if "y" in rx.rflags else rx.compiled.search(s, last)
    if m is None:
        if glob:
            rx.put("lastIndex", 0.0)
        return None
    if glob:
        rx.put("lastIndex", float(m.end()))
    return m


def js_regexp_exec(rx, s):
    m = js_regexp_exec_raw(rx, s)
    return None if m is None else _rx_match_to_array(rx, m, s)


def js_regexp_match(rx, s):
    if "g" not in rx.rflags:
        return js_regexp_exec(rx, s)
    rx.put("lastIndex", 0.0)
    out = []
    pos = 0
    while pos <= len(s):
        m = rx.compiled.match(s, pos) if "y" in rx.rflags else rx.compiled.search(s, pos)
        if m is None:
            break
        out.append(m.group(0))
        pos = m.end() if m.end() > m.start() else m.end() + 1
    return JSArray(out) if out else None


def js_regexp_match_all(rx, s):
    clone = JSRegExp(rx.source, rx.rflags)
    clone.put("lastIndex", rx.get("lastIndex"))

    def gen():
        pos = to_int(clone.get("lastIndex"))
        while pos <= len(s):
            m = clone.compiled.search(s, pos)
            if m is None:
                return
            yield _rx_match_to_array(clone, m, s)
            pos = m.end() if m.end() > m.start() else m.end() + 1
    return js_make_iterator(gen(), _R.RegExpStringIteratorProto)


def js_regexp_replace(rx, s, rep):
    glob = "g" in rx.rflags
    out, pos, search = [], 0, 0
    if glob:
        rx.put("lastIndex", 0.0)
    else:
        search = to_int(rx.get("lastIndex")) if "y" in rx.rflags else 0
    fn = rep if is_callable(rep) else None
    template = None if fn else to_string(rep)
    while search <= len(s):
        m = rx.compiled.match(s, search) if "y" in rx.rflags else rx.compiled.search(s, search)
        if m is None:
            break
        out.append(s[pos:m.start()])
        groups = [None if g is None else g for g in m.groups()]
        if fn:
            call_args = [m.group(0)] + [UNDEF if g is None else g for g in groups] + [float(m.start()), s]
            if rx.group_names:
                named = JSObject(_R.ObjectProto)
                for name in rx.group_names:
                    g = m.group(name)
                    named.props[name] = UNDEF if g is None else g
                call_args.append(named)
            out.append(to_string(fn.call(UNDEF, call_args)))
        else:
            named = {n: m.group(n) for n in rx.group_names} if rx.group_names else None
            out.append(_expand_replacement(template, m.group(0), groups, m.start(), s, named))
        pos = m.end()
        if not glob:
            break
        search = m.end() if m.end() > m.start() else m.end() + 1
    out.append(s[pos:])
    return "".join(out)


def js_regexp_split(rx, s, lim):
    if not s:
        return [] if rx.compiled.match(s) else [s]
    out, p, q = [], 0, 0
    while q < len(s):
        m = rx.compiled.match(s, q)
        if m is None or m.end() == p or (m.end() == q and m.end() == m.start() and q == p):
            q += 1
            continue
        e = min(m.end(), len(s))
        if e == p:
            q += 1
            continue
        out.append(s[p:q])
        if len(out) >= lim:
            return out
        for g in m.groups():
            out.append(UNDEF if g is None else g)
            if len(out) >= lim:
                return out
        p = e
        q = p
    out.append(s[p:])
    return out


def _init_regexp(R):
    P = R.RegExpProto = JSObject(R.ObjectProto)
    R.RegExpStringIteratorProto = JSObject(R.IteratorProto)
    R.RegExpStringIteratorProto.define(SYM_TO_STRING_TAG, "RegExp String Iterator", F_NONENUM | F_READONLY)

    def make(pattern, flags, proto=None):
        if isinstance(pattern, JSRegExp):
            src = pattern.source
            fl = pattern.rflags if flags is UNDEF else to_string(flags)
        else:
            src = "(?:)" if pattern is UNDEF else to_string(pattern)
            fl = "" if flags is UNDEF else to_string(flags)
        return JSRegExp(src, fl, proto)

    def construct(args, nt):
        return make(_arg(args, 0), _arg(args, 1), _proto_from(nt, P))

    def call(this, args):
        if isinstance(_arg(args, 0), JSRegExp) and _arg(args, 1) is UNDEF:
            return args[0]
        return make(_arg(args, 0), _arg(args, 1))
    RC = _make_ctor(R, "RegExp", call, construct, 2, P)
    R.new_regexp = lambda pattern, flags: JSRegExp(pattern, flags)
    RC.instance_check = lambda v: isinstance(v, JSRegExp)

    @_def(RC, "escape", 1)
    def _(this, args):
        return _jsre.sub(r"[\\^$.*+?()\[\]{}|/-]", lambda m: "\\" + m.group(0), to_string(_arg(args, 0)))

    def this_rx(this, name):
        if not isinstance(this, JSRegExp):
            throw_error("TypeError", f"Method RegExp.prototype.{name} called on incompatible receiver {_js_expr_shown(this)}")
        return this

    @_def(P, "exec", 1)
    def _(this, args):
        return js_regexp_exec(this_rx(this, "exec"), to_string(_arg(args, 0)))

    @_def(P, "test", 1)
    def _(this, args):
        return js_regexp_exec_raw(this_rx(this, "test"), to_string(_arg(args, 0))) is not None

    @_def(P, "toString")
    def _(this, args):
        if isinstance(this, JSRegExp):
            return f"/{_rx_display_source(this.source)}/{this.rflags}"
        return f"/{to_string(get_member(this, 'source'))}/{to_string(get_member(this, 'flags'))}"

    @_getter(P, "source")
    def _(this, args):
        return "(?:)" if this is P else _rx_display_source(this_rx(this, "source").source)

    @_getter(P, "flags")
    def _(this, args):
        return "" if this is P else this_rx(this, "flags").rflags

    for name, ch in (("global", "g"), ("ignoreCase", "i"), ("multiline", "m"), ("dotAll", "s"),
                     ("unicode", "u"), ("sticky", "y"), ("hasIndices", "d"), ("unicodeSets", "v")):
        _getter(P, name)(lambda this, args, ch=ch: UNDEF if this is P else ch in this_rx(this, "flags").rflags)


def _rx_display_source(src):
    out, i, in_class = [], 0, False
    while i < len(src):
        c = src[i]
        if c == "\\":
            out.append(src[i:i + 2])
            i += 2
            continue
        if c == "[":
            in_class = True
        elif c == "]":
            in_class = False
        if c == "/" and not in_class:
            out.append("\\/")
        elif c == "\n":
            out.append("\\n")
        else:
            out.append(c)
        i += 1
    return "".join(out) or "(?:)"


# ================================================================================== Date
_MS_DAY = 86400000
_DAY_NAMES = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
_DAY_FULL = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
_MONTH_NAMES = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
_MONTH_FULL = ["January", "February", "March", "April", "May", "June", "July", "August", "September",
               "October", "November", "December"]


def _days_from_civil(y, m, d):
    y -= m <= 2
    era = (y if y >= 0 else y - 399) // 400
    yoe = y - era * 400
    doy = (153 * (m + (-3 if m > 2 else 9)) + 2) // 5 + d - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def _civil_from_days(z):
    z += 719468
    era = (z if z >= 0 else z - 146096) // 146097
    doe = z - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    y = yoe + era * 400
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    d = doy - (153 * mp + 2) // 5 + 1
    m = mp + (3 if mp < 10 else -9)
    return y + (m <= 2), m, d


def _make_day(y, mo, d):
    y += mo // 12
    mo = mo % 12
    return _days_from_civil(int(y), int(mo) + 1, 1) + int(d) - 1


def _make_time_value(y, mo, d, h=0, mi=0, s=0, ms=0):
    vals = (y, mo, d, h, mi, s, ms)
    if any(v != v or v in (_INF, -_INF) for v in vals):
        return _NAN
    try:
        return float(_make_day(int(y), int(mo), int(d)) * _MS_DAY + int(h) * 3600000 + int(mi) * 60000 + int(s) * 1000 + int(ms))
    except OverflowError:                                  # 1e300 of anything: far outside the range a Date can hold
        return _NAN


def _time_clip(t):
    if t != t or abs(t) > 8.64e15:
        return _NAN
    return float(int(t)) + 0.0


def _local_offset_ms(t_utc):
    """Offset of local time from UTC, in ms, at the UTC instant t_utc."""
    if t_utc != t_utc:
        return 0.0
    try:
        sec = t_utc / 1000.0
        return _jsdatetime.datetime.fromtimestamp(sec, _jsdatetime.timezone.utc).astimezone().utcoffset().total_seconds() * 1000.0
    except (OverflowError, OSError, ValueError):
        try:
            return -_jstime.timezone * 1000.0
        except Exception:
            return 0.0


def _decompose(t):
    """ms since epoch (already shifted to the wanted zone) -> (y, mo0, d, h, mi, s, ms, weekday)."""
    days = int(t // _MS_DAY)
    rem = int(t - days * _MS_DAY)
    y, m, d = _civil_from_days(days)
    return y, m - 1, d, rem // 3600000, rem // 60000 % 60, rem // 1000 % 60, rem % 1000, (days + 4) % 7


class JSDate(JSObject):
    def __init__(self, t, proto=None):
        super().__init__(_R.DateProto if proto is None else proto, "Date")
        self.time = t

    def parts(self, utc):
        t = self.time if utc else self.time + _local_offset_ms(self.time)
        return _decompose(t)


def js_new_date_ms(ms):
    return JSDate(_time_clip(ms))


_ISO_RE = _jsre.compile(
    r"^([+-]\d{6}|\d{4})(?:-(\d\d)(?:-(\d\d))?)?(?:[T ](\d\d):(\d\d)(?::(\d\d)(?:[.,](\d{1,9}))?)?)?\s*(Z|[+-]\d\d:?\d\d)?$", _jsre.I)
_MONTH_LOOKUP = {m.lower(): i for i, m in enumerate(_MONTH_NAMES)}


def js_parse_date(s):
    s = s.strip()
    m = _ISO_RE.match(s)
    if m:
        y, mo, d, h, mi, sec, frac, tz = m.groups()
        t = _make_time_value(int(y), int(mo or 1) - 1, int(d or 1), int(h or 0), int(mi or 0), int(sec or 0),
                             int((frac or "0").ljust(3, "0")[:3]))
        if int(mo or 1) > 12 or int(d or 1) > 31 or int(h or 0) > 24 or int(mi or 0) > 59:
            return _NAN
        if tz:
            if tz.upper() != "Z":
                sign = 1 if tz[0] == "+" else -1
                digits = tz[1:].replace(":", "")
                t -= sign * (int(digits[:2]) * 60 + int(digits[2:])) * 60000
        elif h is not None:                              # date-time with no offset is local time
            t -= _local_offset_ms(t)
        return _time_clip(t)
    return _time_clip(_js_parse_loose(s))


def _js_parse_loose(s):
    s2 = _jsre.sub(r"\([^)]*\)", "", s).strip()
    tz_ms = None
    mt = _jsre.search(r"(?:GMT|UTC|Z)?\s*([+-]\d{2}):?(\d{2})\s*$", s2)
    if mt and _jsre.search(r"\d:\d\d", s2):
        tz_ms = (1 if mt.group(1)[0] == "+" else -1) * (abs(int(mt.group(1))) * 60 + int(mt.group(2))) * 60000
        s2 = s2[:mt.start()].strip()
    elif _jsre.search(r"\b(GMT|UTC|Z)\s*$", s2, _jsre.I):
        tz_ms = 0
        s2 = _jsre.sub(r"\s*\b(GMT|UTC|Z)\s*$", "", s2, flags=_jsre.I)
    s2 = _jsre.sub(r"^(Sun|Mon|Tue|Wed|Thu|Fri|Sat)[a-z]*,?\s+", "", s2, flags=_jsre.I)
    time_m = _jsre.search(r"(\d{1,2}):(\d\d)(?::(\d\d)(?:\.(\d+))?)?\s*([AP]M)?", s2, _jsre.I)
    h = mi = sec = ms = 0
    if time_m:
        h, mi = int(time_m.group(1)), int(time_m.group(2))
        sec = int(time_m.group(3) or 0)
        ms = int((time_m.group(4) or "0").ljust(3, "0")[:3])
        ap = (time_m.group(5) or "").upper()
        if ap == "PM" and h < 12:
            h += 12
        if ap == "AM" and h == 12:
            h = 0
        s2 = (s2[:time_m.start()] + " " + s2[time_m.end():]).strip()
    y = mo = d = None
    m = _jsre.match(r"^(\d{4})[/-](\d{1,2})[/-](\d{1,2})$", s2)
    if m:
        y, mo, d = int(m.group(1)), int(m.group(2)) - 1, int(m.group(3))
    if y is None:
        m = _jsre.match(r"^(\d{1,2})[/-](\d{1,2})[/-](\d{2,4})$", s2)
        if m:
            mo, d, y = int(m.group(1)) - 1, int(m.group(2)), int(m.group(3))
            if y < 100:
                y += 2000 if y < 50 else 1900
    if y is None:
        m = _jsre.match(r"^([A-Za-z]{3,})\.?\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(\d{4})$", s2)
        if m and m.group(1)[:3].lower() in _MONTH_LOOKUP:
            mo, d, y = _MONTH_LOOKUP[m.group(1)[:3].lower()], int(m.group(2)), int(m.group(3))
    if y is None:
        m = _jsre.match(r"^(\d{1,2})\s+([A-Za-z]{3,})\.?,?\s+(\d{4})$", s2)
        if m and m.group(2)[:3].lower() in _MONTH_LOOKUP:
            d, mo, y = int(m.group(1)), _MONTH_LOOKUP[m.group(2)[:3].lower()], int(m.group(3))
    if y is None:
        m = _jsre.match(r"^([A-Za-z]{3,})\.?\s+(\d{4})$", s2)
        if m and m.group(1)[:3].lower() in _MONTH_LOOKUP:
            mo, d, y = _MONTH_LOOKUP[m.group(1)[:3].lower()], 1, int(m.group(2))
    if y is None:
        return _NAN
    t = _make_time_value(y, mo, d, h, mi, sec, ms)
    if tz_ms is not None:
        return t - tz_ms
    return t - _local_offset_ms(t)


def _tz_name(t):
    off = _local_offset_ms(t)
    names = {0: "Coordinated Universal Time"}
    if off == 0:
        try:
            if _jstime.tzname[0] in ("UTC", "GMT") or True:
                return names[0]
        except Exception:
            return names[0]
    try:
        abbr = _jstime.tzname[1 if _jstime.daylight and _jstime.localtime(t / 1000).tm_isdst > 0 else 0]
    except Exception:
        abbr = "Local Time"
    return abbr


def _fmt_offset(t, colon=False):
    off = int(_local_offset_ms(t) // 60000)
    sign = "+" if off >= 0 else "-"
    off = abs(off)
    return f"GMT{sign}{off // 60:02d}{':' if colon else ''}{off % 60:02d}"


def _date_to_string(d, part):
    if d.time != d.time:
        return "Invalid Date"
    y, mo, dd, h, mi, s, ms, wd = d.parts(False)
    date = f"{_DAY_NAMES[wd]} {_MONTH_NAMES[mo]} {dd:02d} {y:04d}" if y >= 0 else f"{_DAY_NAMES[wd]} {_MONTH_NAMES[mo]} {dd:02d} -{abs(y):06d}"
    time = f"{h:02d}:{mi:02d}:{s:02d} {_fmt_offset(d.time)} ({_tz_name(d.time)})"
    return date if part == "date" else (time if part == "time" else f"{date} {time}")


def _locale_date_string(d, which, options):
    if d.time != d.time:
        return "Invalid Date"
    opts = {}
    use_utc = False
    if isinstance(options, JSObject):
        for k in options.own_keys(True, False):
            opts[k] = options.get(k)
        use_utc = opts.get("timeZone") in ("UTC", "Etc/UTC", "GMT")
    y, mo, dd, h, mi, s, ms, wd = d.parts(use_utc)
    has_date = any(k in opts for k in ("year", "month", "day", "weekday"))
    has_time = any(k in opts for k in ("hour", "minute", "second"))
    if not has_date and not has_time:
        if which in ("date", "both"):
            opts.update(year="numeric", month="numeric", day="numeric")
        if which in ("time", "both"):
            opts.update(hour="numeric", minute="2-digit", second="2-digit")
    elif which == "date" and not has_date:
        opts.update(year="numeric", month="numeric", day="numeric")
    elif which == "time" and not has_time:
        opts.update(hour="numeric", minute="2-digit", second="2-digit")

    def num(v, style):
        return f"{v:02d}" if style == "2-digit" else str(v)
    date_str = ""
    mon, day, yr, wk = opts.get("month"), opts.get("day"), opts.get("year"), opts.get("weekday")
    wk_s = (_DAY_FULL[wd] if wk == "long" else _DAY_NAMES[wd]) if wk else ""
    if mon in ("long", "short", "narrow"):
        mname = _MONTH_FULL[mo] if mon == "long" else (_MONTH_NAMES[mo] if mon == "short" else _MONTH_FULL[mo][0])
        parts = mname
        if day:
            parts += " " + num(dd, day)
        if yr:
            parts += (", " if day else " ") + (str(y) if yr == "numeric" else f"{y % 100:02d}")
        date_str = (wk_s + ", " if wk_s else "") + parts
    else:
        segs = []
        if mon:
            segs.append(num(mo + 1, mon))
        if day:
            segs.append(num(dd, day))
        if yr:
            segs.append(str(y) if yr == "numeric" else f"{y % 100:02d}")
        date_str = "/".join(segs)
        if wk_s:
            date_str = wk_s + (", " + date_str if date_str else "")
    time_str = ""
    if any(k in opts for k in ("hour", "minute", "second")):
        h12 = opts.get("hour12")
        h12 = True if h12 is UNDEF or h12 is None else to_boolean(h12)
        if opts.get("hourCycle") in ("h23", "h24"):
            h12 = False
        hr = opts.get("hour")
        parts = []
        if hr:
            if h12:
                hh = h % 12 or 12
                parts.append(num(hh, hr))
            else:
                parts.append(f"{h:02d}")
        if opts.get("minute"):
            parts.append(f"{mi:02d}" if hr or opts.get("minute") == "2-digit" else str(mi))
        if opts.get("second"):
            parts.append(f"{s:02d}" if parts or opts.get("second") == "2-digit" else str(s))
        time_str = ":".join(parts)
        if hr and h12:
            time_str += " AM" if h < 12 else " PM"
    if date_str and time_str:
        return f"{date_str}, {time_str}"
    return date_str or time_str


def _init_date(R):
    P = R.DateProto = JSObject(R.ObjectProto)

    def construct(args, nt):
        proto = _proto_from(nt, P)
        if not args:
            return JSDate(_time_clip(float(int(_LOOP.now()))), proto)
        if len(args) == 1:
            v = args[0]
            if isinstance(v, JSDate):
                return JSDate(v.time, proto)
            v = to_primitive(v)
            if type(v) is str:
                return JSDate(js_parse_date(v), proto)
            return JSDate(_time_clip(to_number(v)), proto)
        nums = [to_number(a) for a in args[:7]]
        while len(nums) < 7:
            nums.append(1.0 if len(nums) == 2 else 0.0)
        y = nums[0]
        if y == y and y not in (_INF, -_INF) and 0 <= int(y) <= 99:
            y = 1900 + int(y)
        t = _make_time_value(y, nums[1], nums[2], nums[3], nums[4], nums[5], nums[6])
        return JSDate(_time_clip(t - _local_offset_ms(t)) if t == t else _NAN, proto)

    def call(this, args):
        return _date_to_string(JSDate(float(int(_LOOP.now()))), "both")
    D = _make_ctor(R, "Date", call, construct, 7, P)
    D.instance_check = lambda v: isinstance(v, JSDate)

    @_def(D, "now", 0)
    def _(this, args):
        return float(int(_LOOP.now()))

    @_def(D, "parse", 1)
    def _(this, args):
        return js_parse_date(to_string(_arg(args, 0)))

    @_def(D, "UTC", 7)
    def _(this, args):
        nums = [to_number(a) for a in args[:7]]
        while len(nums) < 7:
            nums.append(1.0 if len(nums) == 2 else 0.0)
        y = nums[0]
        if y == y and y not in (_INF, -_INF) and 0 <= int(y) <= 99:
            y = 1900 + int(y)
        return _time_clip(_make_time_value(y, nums[1], nums[2], nums[3], nums[4], nums[5], nums[6]))

    def this_date(this):
        if not isinstance(this, JSDate):
            throw_error("TypeError", "this is not a Date object.")
        return this

    def getter(name, index, utc):
        def native(this, args):
            d = this_date(this)
            if d.time != d.time:
                return _NAN
            return float(d.parts(utc)[index])
        P.define(name, JSNative(name, native, 0), F_HIDDEN)
    for base, idx in (("FullYear", 0), ("Month", 1), ("Date", 2), ("Hours", 3), ("Minutes", 4), ("Seconds", 5),
                      ("Milliseconds", 6), ("Day", 7)):
        getter("get" + base, idx, False)
        getter("getUTC" + base, idx, True)

    @_def(P, "getTime", 0)
    def _(this, args):
        return this_date(this).time

    P.define("valueOf", P.props["getTime"], F_HIDDEN)

    @_def(P, "getYear", 0)
    def _(this, args):
        d = this_date(this)
        return _NAN if d.time != d.time else float(d.parts(False)[0] - 1900)

    @_def(P, "getTimezoneOffset", 0)
    def _(this, args):
        d = this_date(this)
        return _NAN if d.time != d.time else -_local_offset_ms(d.time) / 60000.0

    def setter(name, first, count, utc):
        # first: component index to set (0 year .. 6 ms); count: how many consecutive components accepted
        def native(this, args):
            d = this_date(this)
            if d.time != d.time and first != 0:
                return _NAN
            parts = list(d.parts(utc)[:7]) if d.time == d.time else [1970, 0, 1, 0, 0, 0, 0]
            vals = [to_number(a) for a in args[:count]]
            if not vals:
                d.time = _NAN
                return _NAN
            for i, v in enumerate(vals):
                parts[first + i] = v
            t = _make_time_value(*parts)
            if t == t and not utc:
                t -= _local_offset_ms(t - _local_offset_ms(t))
            d.time = _time_clip(t)
            return d.time
        P.define(name, JSNative(name, native, count), F_HIDDEN)
    for base, first, count in (("FullYear", 0, 3), ("Month", 1, 2), ("Date", 2, 1), ("Hours", 3, 4),
                               ("Minutes", 4, 3), ("Seconds", 5, 2), ("Milliseconds", 6, 1)):
        setter("set" + base, first, count, False)
        setter("setUTC" + base, first, count, True)

    @_def(P, "setTime", 1)
    def _(this, args):
        d = this_date(this)
        d.time = _time_clip(to_number(_arg(args, 0)))
        return d.time

    @_def(P, "toISOString", 0)
    def _(this, args):
        d = this_date(this)
        if d.time != d.time:
            throw_error("RangeError", "Invalid time value")
        y, mo, dd, h, mi, s, ms, wd = d.parts(True)
        ys = f"{y:04d}" if 0 <= y <= 9999 else (f"+{y:06d}" if y > 0 else f"-{abs(y):06d}")
        return f"{ys}-{mo + 1:02d}-{dd:02d}T{h:02d}:{mi:02d}:{s:02d}.{ms:03d}Z"

    @_def(P, "toJSON", 1)
    def _(this, args):
        tv = to_primitive(this, "number")
        if type(tv) in _NUM_TYPES and (tv != tv or tv in (_INF, -_INF)):
            return None
        return js_call(get_member(this, "toISOString"), this, [])

    for name, part in (("toString", "both"), ("toDateString", "date"), ("toTimeString", "time")):
        P.define(name, JSNative(name, lambda this, args, part=part: _date_to_string(this_date(this), part), 0), F_HIDDEN)

    @_def(P, "toUTCString", 0)
    def _(this, args):
        d = this_date(this)
        if d.time != d.time:
            return "Invalid Date"
        y, mo, dd, h, mi, s, ms, wd = d.parts(True)
        return f"{_DAY_NAMES[wd]}, {dd:02d} {_MONTH_NAMES[mo]} {y:04d} {h:02d}:{mi:02d}:{s:02d} GMT"
    P.define("toGMTString", P.props["toUTCString"], F_HIDDEN)

    for name, which in (("toLocaleDateString", "date"), ("toLocaleTimeString", "time"), ("toLocaleString", "both")):
        P.define(name, JSNative(name, lambda this, args, which=which: _locale_date_string(this_date(this), which, _arg(args, 1)), 0), F_HIDDEN)

    def to_prim(this, args):
        hint = _arg(args, 0)
        if hint not in ("string", "default", "number"):
            throw_error("TypeError", "Invalid hint: " + js_describe(hint))
        d = this_date(this)
        if hint == "number":
            return d.time
        return _date_to_string(d, "both")
    P.define(SYM_TO_PRIMITIVE, JSNative("[Symbol.toPrimitive]", to_prim, 1), F_NONENUM | F_READONLY)


# ======================================================================== Reflect / Proxy
class JSProxy(JSObject):
    def __init__(self, target, handler):
        # Not super(): JSProxyCallable(JSProxy, JSFunctionBase) would send this to JSFunctionBase.__init__, which takes one argument.
        JSObject.__init__(self, target.proto, "Object")
        self.target, self.handler = target, handler
        self.cls = target.cls

    def trap(self, name):
        if self.handler is None:
            throw_error("TypeError", f"Cannot perform '{name}' on a proxy that has been revoked")
        t = self.handler.get(name)
        return t if is_callable(t) else None

    @staticmethod
    def kv(key):
        return key

    def get_own_prop(self, key):
        t = self.trap("getOwnPropertyDescriptor")
        if t is not None:
            d = t.call(self.handler, [self.target, key])
            if d is UNDEF:
                return MISSING
            return d.get("value") if isinstance(d, JSObject) and d.has("value") else UNDEF
        v = self.target.get_own_prop(key)
        return v

    def get(self, key, receiver=None):
        t = self.trap("get")
        if t is not None:
            return t.call(self.handler, [self.target, key, self if receiver is None else receiver])
        return self.target.get(key, self if receiver is None else receiver)

    def put(self, key, value, receiver=None):
        t = self.trap("set")
        if t is not None:
            ok = t.call(self.handler, [self.target, key, value, self if receiver is None else receiver])
            if not to_boolean(ok):
                pass
            return
        self.target.put(key, value, receiver)

    def set_own(self, key, value):
        t = self.trap("defineProperty")
        if t is not None:
            d = js_obj(value=value, writable=True, enumerable=True, configurable=True)
            t.call(self.handler, [self.target, key, d])
            return
        self.target.set_own(key, value)

    def has(self, key):
        t = self.trap("has")
        if t is not None:
            return to_boolean(t.call(self.handler, [self.target, key]))
        return self.target.has(key)

    def has_own(self, key):
        return self.get_own_prop(key) is not MISSING

    def delete_own(self, key):
        t = self.trap("deleteProperty")
        if t is not None:
            return to_boolean(t.call(self.handler, [self.target, key]))
        return self.target.delete_own(key)

    def flags(self, key):
        return self.target.flags(key)

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        t = self.trap("ownKeys")
        if t is not None:
            keys = list(js_iterate(t.call(self.handler, [self.target])))
            return [k for k in keys if (isinstance(k, str) and strings) or (isinstance(k, JSSymbol) and symbols)]
        return self.target.own_keys(strings, symbols, enumerable_only)


class JSProxyCallable(JSProxy, JSFunctionBase):
    is_callable = True

    def call(self, this, args):
        t = self.trap("apply")
        if t is not None:
            return t.call(self.handler, [self.target, this, JSArray(list(args))])
        return self.target.call(this, args)

    def construct(self, args, new_target=None):
        t = self.trap("construct")
        if t is not None:
            r = t.call(self.handler, [self.target, JSArray(list(args)), self if new_target is None else new_target])
            if not isinstance(r, JSObject):
                throw_error("TypeError", "proxy [[Construct]] must return an object")
            return r
        return self.target.construct(args, self.target if new_target in (None, self) else new_target)


def _init_reflect(R):
    # --- Proxy
    P = JSObject(R.ObjectProto)

    def construct(args, nt):
        target, handler = _arg(args, 0), _arg(args, 1)
        if not isinstance(target, JSObject) or not isinstance(handler, JSObject):
            throw_error("TypeError", "Cannot create proxy with a non-object as target or handler")
        cls = JSProxyCallable if target.is_callable else JSProxy
        return cls(target, handler)

    def call(this, args):
        throw_error("TypeError", "Constructor Proxy requires 'new'")
    X = JSNative("Proxy", call, 2, construct)
    R.globals["Proxy"] = X

    @_def(X, "revocable", 2)
    def _(this, args):
        p = construct(args, X)
        out = JSObject(R.ObjectProto)
        out.props["proxy"] = p

        def revoke(t, a):
            p.handler = None
            return UNDEF
        out.props["revoke"] = JSNative("", revoke, 0)
        return out

    # --- Reflect
    Rf = JSObject(R.ObjectProto)
    R.globals["Reflect"] = Rf
    Rf.define(SYM_TO_STRING_TAG, "Reflect", F_NONENUM | F_READONLY)

    def need_obj(v, name):
        if not isinstance(v, JSObject):
            throw_error("TypeError", f"Reflect.{name} called on non-object")
        return v

    @_def(Rf, "apply", 3)
    def _(this, args):
        return js_call(_arg(args, 0), _arg(args, 1), list(js_iterate(_arg(args, 2))))

    @_def(Rf, "construct", 2)
    def _(this, args):
        fn = _arg(args, 0)
        nt = _arg(args, 2) if len(args) > 2 else fn
        if not is_callable(fn):
            throw_error("TypeError", f"{js_describe(fn)} is not a constructor")
        return fn.construct(list(js_iterate(_arg(args, 1))), nt)

    @_def(Rf, "defineProperty", 3)
    def _(this, args):
        try:
            js_define_property(need_obj(_arg(args, 0), "defineProperty"), to_key(_arg(args, 1)), _arg(args, 2))
            return True
        except JSThrow:
            return False

    @_def(Rf, "deleteProperty", 2)
    def _(this, args):
        return need_obj(_arg(args, 0), "deleteProperty").delete_own(to_key(_arg(args, 1)))

    @_def(Rf, "get", 2)
    def _(this, args):
        o = need_obj(_arg(args, 0), "get")
        return o.get(to_key(_arg(args, 1)), args[2] if len(args) > 2 else None)

    @_def(Rf, "set", 3)
    def _(this, args):
        o = need_obj(_arg(args, 0), "set")
        k = to_key(_arg(args, 1))
        if o.flags(k) & F_READONLY:
            return False
        o.put(k, _arg(args, 2), args[3] if len(args) > 3 else None)
        return True

    @_def(Rf, "has", 2)
    def _(this, args):
        return need_obj(_arg(args, 0), "has").has(to_key(_arg(args, 1)))

    @_def(Rf, "ownKeys", 1)
    def _(this, args):
        return JSArray(need_obj(_arg(args, 0), "ownKeys").own_keys(True, True, enumerable_only=False))

    @_def(Rf, "getPrototypeOf", 1)
    def _(this, args):
        return need_obj(_arg(args, 0), "getPrototypeOf").proto

    @_def(Rf, "setPrototypeOf", 2)
    def _(this, args):
        o = need_obj(_arg(args, 0), "setPrototypeOf")
        p = _arg(args, 1)
        if not (isinstance(p, JSObject) or p is None):
            throw_error("TypeError", "Object prototype may only be an Object or null")
        o.proto = p
        return True

    @_def(Rf, "getOwnPropertyDescriptor", 2)
    def _(this, args):
        return js_get_descriptor(need_obj(_arg(args, 0), "getOwnPropertyDescriptor"), to_key(_arg(args, 1)))

    @_def(Rf, "isExtensible", 1)
    def _(this, args):
        return need_obj(_arg(args, 0), "isExtensible").extensible

    @_def(Rf, "preventExtensions", 1)
    def _(this, args):
        need_obj(_arg(args, 0), "preventExtensions").extensible = False
        return True


# ===================================================================== inspect (util.inspect port)
_JS_KEY_RE = _jsre.compile(r"^[a-zA-Z_][a-zA-Z_0-9]*$")
_JS_ESC_TABLE = {"\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r", "\\": "\\\\"}


def _js_str_escape(s):
    quote = "'"
    if "'" in s:
        if '"' not in s:
            quote = '"'
        elif "`" not in s and "${" not in s:
            quote = "`"
    out = []
    for ch in s:
        if ch == quote:
            out.append("\\" + ch)
        elif ch in _JS_ESC_TABLE:
            out.append(_JS_ESC_TABLE[ch])
        elif ord(ch) < 0x20 or ord(ch) == 0x7f:
            out.append("\\x%02X" % ord(ch))
        elif 0xD800 <= ord(ch) <= 0xDFFF:
            out.append("\\u%04X" % ord(ch))
        else:
            out.append(ch)
    return quote + "".join(out) + quote


class _InspectCtx:
    def __init__(self, depth=2, break_length=80, compact=3, max_array=100, max_string=10000, show_hidden=False):
        self.depth = depth
        self.break_length = break_length
        self.compact = compact
        self.max_array = max_array
        self.max_string = max_string
        self.show_hidden = show_hidden
        self.seen = []
        self.circular = {}
        self.indentation_lvl = 0
        self.current_depth = 0


def js_inspect(value, depth=2, break_length=80, compact=3, show_hidden=False, max_array=100):
    ctx = _InspectCtx(depth, break_length, compact, max_array, 10000, show_hidden)
    return _fmt_value(ctx, value, 0, False)


def _fmt_primitive(ctx, v):
    t = type(v)
    if t is str:
        trailer = ""
        if len(v) > ctx.max_string:
            remaining = len(v) - ctx.max_string
            v = v[:ctx.max_string]
            trailer = f"... {remaining} more character{'s' if remaining > 1 else ''}"
        if ctx.compact is not True and len(v) > 16 and len(v) > ctx.break_length - ctx.indentation_lvl - 4:
            parts = _jsre.findall(r"[^\n]*\n|[^\n]+$", v) or [v]
            if len(parts) > 1:
                return (" +\n" + " " * (ctx.indentation_lvl + 2)).join(_js_str_escape(p) for p in parts) + trailer
        return _js_str_escape(v) + trailer
    if t is JSBigInt:
        return f"{int(v)}n"
    if t is float or t is int:
        return "-0" if (v == 0 and _jsmath.copysign(1, v) < 0) else _js_num_to_str(float(v))
    if t is bool:
        return "true" if v else "false"
    if v is UNDEF:
        return "undefined"
    if v is None:
        return "null"
    if t is JSSymbol:
        return f"Symbol({v.description or ''})"
    return str(v)


def _js_get_constructor_name(obj):
    o = obj
    first = True
    while o is not None:
        d = o.props.get("constructor") if not isinstance(o, JSProxy) else None
        if d is not None and isinstance(d, JSObject) and d.is_callable:
            name = d.get("name")
            if isinstance(name, str) and name != "" and (not first or True):
                return name
        o = o.proto
        first = False
    return None


def _fmt_value(ctx, value, recurse_times, typed=False):
    if not isinstance(value, JSObject):
        return _fmt_primitive(ctx, value)
    if isinstance(value, JSHost) and getattr(value.bridge, "inspect", None) is not None:
        custom = value.bridge.inspect(value)
        if custom is not None:
            return custom
    if any(value is s for s in ctx.seen):
        idx = None
        for k, v in ctx.circular.items():
            if v[0] is value:
                idx = v[1]
        if idx is None:
            idx = len(ctx.circular) + 1
            ctx.circular[id(value)] = (value, idx)
        return f"[Circular *{idx}]"
    return _fmt_raw(ctx, value, recurse_times, typed)


def _prefix(constructor, tag, fallback, size=""):
    if constructor is None:
        if tag != "" and fallback != tag:
            return f"[{fallback}{size}: null prototype] [{tag}] "
        return f"[{fallback}{size}: null prototype] "
    if tag != "" and constructor != tag:
        return f"{constructor}{size} [{tag}] "
    return f"{constructor}{size} "


def _keys_of(ctx, value, exclude_indices=False):
    keys = []
    for k in value.own_keys(True, False, enumerable_only=not ctx.show_hidden):
        if exclude_indices and k.__class__ is str and _js_array_index(k) >= 0:
            continue
        keys.append(k)
    for k in value.own_keys(False, True, enumerable_only=True):
        keys.append(k)
    return keys


def _function_base(value, constructor, tag):
    src = value.source_text() if isinstance(value, JSFunction) else ""
    if isinstance(value, JSFunction) and value.is_class_ctor:
        name = value.get("name")
        base = f"[class {name}" if isinstance(name, str) and name else "[class (anonymous)"
        sup = value.proto
        if isinstance(sup, JSObject) and sup is not _R.FunctionProto:
            sn = sup.get("name")
            if isinstance(sn, str) and sn:
                base += f" extends {sn}"
        base += "]"
        if constructor not in ("Function", None):
            base += f" {constructor}"
        if tag != "" and constructor != tag:
            base += f" [{tag}]"
        return base
    typ = "Function"
    if isinstance(value, JSFunction):
        if value.node.is_gen:
            typ = "Generator" + typ
        if value.node.is_async:
            typ = "Async" + typ
    base = f"[{typ}"
    if constructor is None:
        base += " (null prototype)"
    name = value.get("name")
    base += " (anonymous)" if name == "" or not isinstance(name, str) else f": {name}"
    base += "]"
    if constructor != typ and constructor is not None and constructor != "Function":
        base += f" {constructor}"
    if tag != "" and constructor != tag:
        base += f" [{tag}]"
    return base


def _fmt_error(ctx, err, nested):
    name = err.get("name")
    msg = err.get("message")
    stack = err.get("stack")
    name = "Error" if name is UNDEF else to_string(name)
    msg = "" if msg is UNDEF else to_string(msg)
    first = f"{name}: {msg}" if msg else name
    if isinstance(stack, str) and stack:
        head = stack.split("\n    at ")[0]
        if head and not head.startswith(first.split(":")[0]) and False:
            first = head
        elif head:
            first = head if head.count("\n") == 0 else first
    cause = err.get("cause") if err.has_own("cause") else UNDEF
    return first, (f"[{first}]" if nested else first)


def _group_array_elements(ctx, output, value):
    total_length = 0
    max_length = 0
    i = 0
    output_length = len(output)
    if ctx.max_array < len(output):
        output_length -= 1
    separator_space = 2
    data_len = [0] * output_length
    while i < output_length:
        ln = len(output[i])
        data_len[i] = ln
        total_length += ln + separator_space
        if max_length < ln:
            max_length = ln
        i += 1
    actual_max = max_length + separator_space
    if actual_max * 3 + ctx.indentation_lvl < ctx.break_length and \
            (total_length / actual_max > 5 or max_length <= 6):
        approx_char_heights = 2.5
        average_bias = _jsmath.sqrt(actual_max - total_length / len(output))
        biased_max = max(actual_max - 3 - average_bias, 1)
        columns = min(
            int(_js_round_half_up(_jsmath.sqrt(approx_char_heights * biased_max * output_length) / biased_max)),
            (ctx.break_length - ctx.indentation_lvl) // actual_max,
            ctx.compact * 4,
            15,
        )
        if columns <= 1:
            return output
        tmp = []
        max_line_length = []
        for i in range(columns):
            line_length = 0
            j = i
            while j < len(output):
                if j < output_length and data_len[j] > line_length:
                    line_length = data_len[j]
                j += columns
            max_line_length.append(line_length + separator_space)
        pad_start = True
        if value is not None:
            items = value.items if isinstance(value, JSArray) else []
            for k in range(len(output)):
                if k >= len(items) or type(items[k]) not in _NUM_TYPES:
                    pad_start = False
                    break
        i = 0
        while i < output_length:
            max_i = min(i + columns, output_length)
            s = ""
            j = i
            while j < max_i - 1:
                cell = output[j] + ", "
                width = max_line_length[j - i]
                s += cell.rjust(width) if pad_start else cell.ljust(width)
                j += 1
            if pad_start:
                width = max_line_length[j - i] - separator_space
                s += output[j].rjust(width)
            else:
                s += output[j]
            tmp.append(s)
            i += columns
        if ctx.max_array < len(output):
            tmp.append(output[output_length])
        output = tmp
    return output


def _js_round_half_up(x):
    return _jsmath.floor(x + 0.5)


def _is_below_break_length(ctx, output, start, base):
    total_length = len(output) + start
    if total_length + len(output) > ctx.break_length:
        return False
    for s in output:
        total_length += len(s)
        if total_length > ctx.break_length:
            return False
    return base == "" or "\n" not in base


def _reduce_to_single_string(ctx, output, base, braces, extras_type, recurse_times, value):
    if ctx.compact is not True:
        if isinstance(ctx.compact, int) and ctx.compact >= 1:
            entries = len(output)
            if extras_type == "array_extras" and entries > 6:
                output = _group_array_elements(ctx, output, value)
            if ctx.current_depth - recurse_times < ctx.compact and entries == len(output):
                start = len(output) + ctx.indentation_lvl + len(braces[0]) + len(base) + 10
                if _is_below_break_length(ctx, output, start, base):
                    joined = ", ".join(output)
                    if "\n" not in joined:
                        return (f"{base} " if base else "") + f"{braces[0]} {joined} " + braces[1]
        indentation = "\n" + " " * ctx.indentation_lvl
        return (f"{base} " if base else "") + f"{braces[0]}{indentation}  " + f",{indentation}  ".join(output) + f"{indentation}{braces[1]}"
    return (f"{base} " if base else "") + f"{braces[0]} " + ", ".join(output) + f" {braces[1]}"


def _fmt_property(ctx, value, recurse_times, key, typ):
    raw = value.get_own_prop(key)
    desc_enumerable = not (value.flags(key) & F_NONENUM)
    if isinstance(raw, JSAccessor):
        if raw.get is not None:
            s = "[Getter/Setter]" if raw.set is not None else "[Getter]"
        elif raw.set is not None:
            s = "[Setter]"
        else:
            s = "undefined"
    else:
        v = value.get(key) if raw is MISSING else raw
        if v is not UNDEF or raw is not MISSING:
            diff = 2 if (ctx.compact is not True or typ != "object") else 3
            ctx.indentation_lvl += diff
            s = _fmt_value(ctx, v, recurse_times)
            ctx.indentation_lvl -= diff
        else:
            s = "undefined"
    if typ == "array":
        return s
    if isinstance(key, JSSymbol):
        name = f"[Symbol({key.description or ''})]"
    elif key == "__proto__":
        name = "['__proto__']"
    elif not desc_enumerable:
        name = f"[{key}]"
    elif _JS_KEY_RE.match(key):
        name = key
    else:
        name = _js_str_escape(key)
    return f"{name}: {s}"


def _fmt_raw(ctx, value, recurse_times, typed):
    constructor = _js_get_constructor_name(value)
    tag = ""
    try:
        t = value.get(SYM_TO_STRING_TAG)
        if isinstance(t, str) and t != "" and t != constructor:
            tag = t
    except JSThrow:
        pass
    base = ""
    formatter = None
    braces = ["{", "}"]
    extras_type = "object"
    keys = None
    no_entries_result = None

    if isinstance(value, JSTypedArray):
        keys = []
        prefix = f"{value.tname}({value.n}) "
        if value.n == 0:
            return f"{prefix}[]"
        braces = [f"{prefix}[", "]"]
        proxy = JSArray(value.to_list())
        extras_type = "array_extras"
        formatter = lambda c, v, rt: _fmt_array(c, proxy, rt)
    elif isinstance(value, JSArrayBuffer):
        keys = []
        shown = " ".join(f"{b:02x}" for b in value.data[:50]) + (f" ... {len(value.data) - 50} more byte{'s' if len(value.data) - 50 > 1 else ''}" if len(value.data) > 50 else "")
        braces = ["ArrayBuffer {", "}"]
        formatter = lambda c, v, rt: [f"[Uint8Contents]: <{shown}>", f"byteLength: {len(value.data)}"]
    elif isinstance(value, JSArray) and value.cls == "Array":
        keys = _keys_of(ctx, value, exclude_indices=True)
        prefix = "" if constructor == "Array" and tag == "" else _prefix(constructor, tag, "Array", f"({len(value.items)})")
        braces = [f"{prefix}[", "]"]
        if len(value.items) == 0 and not keys:
            return f"{braces[0]}]"
        extras_type = "array_extras"
        formatter = _fmt_array
    elif isinstance(value, JSCollection) and value.cls == "Set":
        keys = _keys_of(ctx, value)
        prefix = _prefix(constructor, tag, "Set", f"({value.store.live})")
        if value.store.live == 0 and not keys:
            return f"{prefix}{{}}"
        braces = [f"{prefix}{{", "}"]
        formatter = _fmt_set
    elif isinstance(value, JSCollection) and value.cls in ("WeakMap", "WeakSet"):
        return f"{value.cls} {{ <items unknown> }}"
    elif isinstance(value, JSCollection) and value.cls == "Map":
        keys = _keys_of(ctx, value)
        prefix = _prefix(constructor, tag, "Map", f"({value.store.live})")
        if value.store.live == 0 and not keys:
            return f"{prefix}{{}}"
        braces = [f"{prefix}{{", "}"]
        formatter = _fmt_map
    else:
        keys = _keys_of(ctx, value)
        if value.cls == "Arguments":
            braces[0] = "[Arguments] ["
            braces[1] = "]"
            keys = _keys_of(ctx, value, exclude_indices=True)
            if isinstance(value, JSArray):
                extras_type = "array_extras"
                formatter = _fmt_array
                if not value.items and not keys:
                    return "[Arguments] []"
        elif value.is_callable:
            base = _function_base(value, constructor, tag)
            keys = [k for k in keys if k not in ("prototype",)]
            if not keys:
                return base
        elif isinstance(value, JSRegExp):
            base = f"/{_rx_display_source(value.source)}/{value.rflags}"
            prefix = _prefix(constructor, tag, "RegExp")
            if prefix != "RegExp ":
                base = prefix + base
            keys = [k for k in keys if k != "lastIndex"]
            if not keys:
                return base
        elif isinstance(value, JSDate):
            if value.time != value.time:
                base = "Invalid Date"
            else:
                y, mo, dd, h, mi, s, ms, wd = value.parts(True)
                ys = f"{y:04d}" if 0 <= y <= 9999 else (f"+{y:06d}" if y > 0 else f"-{abs(y):06d}")
                base = f"{ys}-{mo + 1:02d}-{dd:02d}T{h:02d}:{mi:02d}:{s:02d}.{ms:03d}Z"
            prefix = _prefix(constructor, tag, "Date")
            if prefix != "Date ":
                base = prefix + base
            if not keys:
                return base
        elif value.cls == "Error":
            first, shown = _fmt_error(ctx, value, recurse_times > 0)
            base = shown
            keys = [k for k in keys if k not in ("stack", "message")]
            if not keys:
                return base
        elif isinstance(value, JSBox):
            tname = {"Number": "Number", "String": "String", "Boolean": "Boolean", "Symbol": "Symbol"}[value.cls]
            inner = _fmt_primitive(_InspectCtx(), value.value) if value.cls != "String" else _js_str_escape(value.value)
            base = f"[{tname}: {inner}]"
            if value.cls == "String":
                keys = [k for k in keys if not (k.__class__ is str and _js_array_index(k) >= 0)]
            if not keys:
                return base
        elif isinstance(value, JSPromise):
            braces[0] = f"{_prefix(constructor, tag, 'Promise')}{{"
            formatter = _fmt_promise
        elif isinstance(value, JSGenerator):
            braces[0] = f"{_prefix(constructor, tag, 'Object')}{{"
            if not keys:
                return f"{braces[0]}}}"
        elif isinstance(value, JSHost) and getattr(value.bridge, "describe", None) is not None:
            base = value.bridge.describe(value)
            keys = []
            return base
        else:
            if constructor == "Object" and tag == "":
                if not keys:
                    return "{}"
            else:
                braces[0] = f"{_prefix(constructor, tag, 'Object')}{{"
                if not keys:
                    return f"{braces[0]}}}"
    if ctx.depth is not None and recurse_times > ctx.depth:
        name = _prefix(constructor, tag, "Object")[:-1]
        if isinstance(value, JSArray):
            name = _prefix(constructor, tag, "Array")[:-1]
        return f"[{name}]"
    recurse_times += 1
    ctx.seen.append(value)
    ctx.current_depth = recurse_times
    output = []
    try:
        if formatter is not None:
            output = formatter(ctx, value, recurse_times)
        for k in keys:
            output.append(_fmt_property(ctx, value, recurse_times, k, extras_type if extras_type == "array_extras" else "object"))
    finally:
        ctx.seen.pop()
    for k, v in list(ctx.circular.items()):
        if v[0] is value:
            ref = f"<ref *{v[1]}>"
            base = ref if base == "" else f"{ref} {base}"
    return _reduce_to_single_string(ctx, output, base, braces, extras_type, recurse_times, value)


def _fmt_array(ctx, value, recurse_times):
    items = value.items
    length = len(items)
    n = min(max(0, ctx.max_array), length)
    remaining = length - n
    output = []
    i = 0
    while i < n:
        if items[i] is HOLE:
            j = i
            while j < length and items[j] is HOLE:
                j += 1
            count = j - i
            output.append(f"<{count} empty item{'s' if count > 1 else ''}>")
            i = j
            if len(output) >= n:
                break
            continue
        ctx.indentation_lvl += 2
        output.append(_fmt_value(ctx, items[i], recurse_times))
        ctx.indentation_lvl -= 2
        i += 1
    if i < length and remaining == 0 and i < n:
        remaining = length - i
    if remaining > 0 and i < length:
        remaining = length - i
        output.append(f"... {remaining} more item{'s' if remaining > 1 else ''}")
    return output


def _fmt_set(ctx, value, recurse_times):
    ctx.indentation_lvl += 2
    out = [_fmt_value(ctx, k, recurse_times) for k, _ in value.store.entries()]
    ctx.indentation_lvl -= 2
    return out


def _fmt_map(ctx, value, recurse_times):
    ctx.indentation_lvl += 2
    out = [f"{_fmt_value(ctx, k, recurse_times)} => {_fmt_value(ctx, v, recurse_times)}" for k, v in value.store.entries()]
    ctx.indentation_lvl -= 2
    return out


def _fmt_promise(ctx, value, recurse_times):
    if value.state == "pending":
        return ["<pending>"]
    ctx.indentation_lvl += 2
    s = _fmt_value(ctx, value.value, recurse_times)
    ctx.indentation_lvl -= 2
    return [s if value.state == "fulfilled" else f"<rejected> {s}"]


# --------------------------------------------------------------------------------- console
def js_format_args(args):
    """util.format / console.log argument formatting."""
    if not args:
        return ""
    first = args[0]
    out = []
    rest = 0
    if type(first) is str:
        if len(args) == 1:
            return first
        i, a, n = 0, 1, len(first)
        buf = []
        while i < n:
            c = first[i]
            if c == "%" and i + 1 < n:
                d = first[i + 1]
                if d == "%":
                    buf.append("%")
                    i += 2
                    continue
                if d in "sdifjoOc" and a < len(args):
                    arg = args[a]
                    a += 1
                    if d == "s":
                        if type(arg) is str:
                            buf.append(arg)
                        elif type(arg) is float or type(arg) is int:
                            buf.append(_fmt_primitive(_InspectCtx(), arg))
                        elif isinstance(arg, JSObject) and not arg.is_callable and arg.cls != "Error":
                            tos = arg.get("toString")
                            if is_callable(tos) and tos is not _R.ObjectProto.props.get("toString") and not isinstance(arg, JSArray):
                                buf.append(to_string(arg))
                            else:
                                buf.append(js_inspect(arg, depth=0))
                        elif isinstance(arg, JSObject):
                            buf.append(to_string(arg) if arg.cls == "Error" else js_inspect(arg, depth=0))
                        else:
                            buf.append(_fmt_primitive(_InspectCtx(), arg) if type(arg) is not JSSymbol else f"Symbol({arg.description or ''})")
                    elif d == "d":
                        if isinstance(arg, JSObject):
                            buf.append("NaN")
                        else:
                            buf.append(_fmt_primitive(_InspectCtx(), to_number(arg)) if type(arg) is not JSSymbol else "NaN")
                    elif d == "i":
                        if isinstance(arg, JSObject) or type(arg) is JSSymbol:
                            buf.append("NaN")
                        else:
                            r = R_parse_int(arg)
                            buf.append(_fmt_primitive(_InspectCtx(), r))
                    elif d == "f":
                        buf.append("NaN" if type(arg) is JSSymbol else _fmt_primitive(_InspectCtx(), R_parse_float(arg)))
                    elif d == "j":
                        try:
                            r = js_json_stringify(arg)
                            buf.append("undefined" if r is UNDEF else r)
                        except JSThrow:
                            buf.append("[Circular]")
                    elif d == "o":
                        buf.append(js_inspect(arg, depth=4, show_hidden=True))
                    elif d == "O":
                        buf.append(js_inspect(arg))
                    elif d == "c":
                        pass
                    i += 2
                    continue
            buf.append(c)
            i += 1
        out.append("".join(buf))
        rest = a
    else:
        rest = 0
    for arg in args[rest:]:
        out.append(arg if type(arg) is str else js_inspect(arg))
    return " ".join(out)


def R_parse_int(v):
    return _R.globals["parseInt"].call(UNDEF, [to_string(v)])


def R_parse_float(v):
    return _R.globals["parseFloat"].call(UNDEF, [to_string(v)])


def _default_console_sink(level, text):
    import sys
    stream = sys.stderr if level in ("warn", "error") else sys.stdout
    print(text, file=stream)


_JS_CONSOLE_SINK = [_default_console_sink]
_JS_CONSOLE_STATE = {"indent": "", "counts": {}, "timers": {}}


def js_console_write(level, text):
    indent = _JS_CONSOLE_STATE["indent"]
    if indent:
        text = "\n".join(indent + line for line in text.split("\n"))
    _JS_CONSOLE_SINK[0](level, text)


def _init_console(R):
    C = JSObject(R.ObjectProto)
    R.globals["console"] = C
    C.define(SYM_TO_STRING_TAG, "console", F_NONENUM | F_READONLY)
    st = _JS_CONSOLE_STATE

    def writer(name, level):
        def native(this, args):
            js_console_write(level, js_format_args(list(args)))
            return UNDEF
        C.define(name, JSNative(name, native, 0), F_HIDDEN | 0)
        C.attrs.pop(name, None)
    for name, level in (("log", "log"), ("info", "info"), ("debug", "log"), ("warn", "warn"),
                        ("error", "error"), ("trace", "error")):
        writer(name, level)

    @_def(C, "dir", 1)
    def _(this, args):
        opts = _arg(args, 1)
        depth = 2
        if isinstance(opts, JSObject):
            d = opts.get("depth")
            if d is None:
                depth = None
            elif d is not UNDEF:
                depth = _INF if d == _INF else to_int(d)
        js_console_write("log", js_inspect(_arg(args, 0), depth=depth))
        return UNDEF

    @_def(C, "assert", 0)
    def _(this, args):
        if not to_boolean(_arg(args, 0)):
            rest = list(args[1:])
            if rest and type(rest[0]) is str:
                rest[0] = "Assertion failed: " + rest[0]
            else:
                rest.insert(0, "Assertion failed")
            js_console_write("error", js_format_args(rest))
        return UNDEF

    @_def(C, "group", 0)
    def _(this, args):
        if args:
            js_console_write("log", js_format_args(list(args)))
        st["indent"] += "  "
        return UNDEF
    C.define("groupCollapsed", C.props["group"], F_HIDDEN)

    @_def(C, "groupEnd", 0)
    def _(this, args):
        st["indent"] = st["indent"][:-2]
        return UNDEF

    @_def(C, "count", 0)
    def _(this, args):
        label = "default" if _arg(args, 0) is UNDEF else to_string(args[0])
        st["counts"][label] = st["counts"].get(label, 0) + 1
        js_console_write("log", f"{label}: {st['counts'][label]}")
        return UNDEF

    @_def(C, "countReset", 0)
    def _(this, args):
        st["counts"].pop("default" if _arg(args, 0) is UNDEF else to_string(args[0]), None)
        return UNDEF

    @_def(C, "time", 0)
    def _(this, args):
        st["timers"]["default" if _arg(args, 0) is UNDEF else to_string(args[0])] = _LOOP.mono()
        return UNDEF

    def time_report(this, args, end):
        label = "default" if _arg(args, 0) is UNDEF else to_string(args[0])
        t0 = st["timers"].get(label)
        if t0 is None:
            return UNDEF
        ms = _LOOP.mono() - t0
        shown = f"{ms:.3f}ms" if ms < 1000 else f"{ms / 1000:.3f}s"
        js_console_write("log", f"{label}: {shown}")
        if end:
            del st["timers"][label]
        return UNDEF
    C.define("timeEnd", JSNative("timeEnd", lambda this, args: time_report(this, args, True), 0), F_HIDDEN)
    C.define("timeLog", JSNative("timeLog", lambda this, args: time_report(this, args, False), 0), F_HIDDEN)
    C.define("clear", JSNative("clear", lambda this, args: UNDEF, 0), F_HIDDEN)

    @_def(C, "table", 1)
    def _(this, args):
        data = _arg(args, 0)
        if not isinstance(data, JSObject):
            js_console_write("log", js_format_args(list(args)))
            return UNDEF
        rows = []
        if isinstance(data, JSArray):
            entries = [(str(i), v) for i, v in enumerate(data.items)]
        else:
            entries = [(k, data.get(k)) for k in data.own_keys(True, False)]
        cols, has_values = [], False
        table = []
        for idx, v in entries:
            row = {}
            if isinstance(v, JSObject) and not v.is_callable:
                for k in v.own_keys(True, False):
                    if k not in cols:
                        cols.append(k)
                    row[k] = _fmt_value(_InspectCtx(depth=0), v.get(k), 1)
                table.append((idx, row, None))
            else:
                has_values = True
                table.append((idx, row, js_inspect(v)))
        headers = ["(index)"] + cols + (["Values"] if has_values else [])
        body = []
        for idx, row, val in table:
            line = [idx] + [row.get(c, "") for c in cols] + ([val if val is not None else ""] if has_values else [])
            body.append(line)
        widths = [max(len(h), *(len(r[i]) for r in body)) + 2 for i, h in enumerate(headers)] if body else [len(h) + 2 for h in headers]

        def center(s, w):
            left = (w - len(s)) // 2
            return " " * left + s + " " * (w - len(s) - left)
        lines = ["┌" + "┬".join("─" * w for w in widths) + "┐",
                 "│" + "│".join(center(h, widths[i]) for i, h in enumerate(headers)) + "│",
                 "├" + "┼".join("─" * w for w in widths) + "┤"]
        for r in body:
            lines.append("│" + "│".join(center(c, widths[i]) for i, c in enumerate(r)) + "│")
        lines.append("└" + "┴".join("─" * w for w in widths) + "┘")
        js_console_write("log", "\n".join(lines))
        return UNDEF


# ================================================================================== the engine
# ============================================================================== polyfills (loaded on demand)
# Web APIs written in JavaScript itself. They are only installed into an engine when a script mentions
# the name, so pages that don't use them pay nothing at start-up.
_JS_POLYFILLS = {
    "URL": (r"\bURL(SearchParams)?\b", r"""
(function () {
  const def = (n, v) => Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true });
  const dec = s => { s = s.replace(/\+/g, " "); try { return decodeURIComponent(s); } catch (e) { return s; } };
  const enc = s => encodeURIComponent(s).replace(/%20/g, "+").replace(/[!'()~]/g, c => "%" + c.charCodeAt(0).toString(16).toUpperCase());
  class URLSearchParams {
    constructor(init = "") {
      this._l = []; this._u = null;
      if (typeof init === "string") {
        if (init[0] === "?") init = init.slice(1);
        for (const p of init.split("&")) {
          if (!p) continue;
          const i = p.indexOf("=");
          this._l.push(i < 0 ? [dec(p), ""] : [dec(p.slice(0, i)), dec(p.slice(i + 1))]);
        }
      } else if (init && typeof init[Symbol.iterator] === "function") {
        for (const [k, v] of init) this._l.push([String(k), String(v)]);
      } else if (init && typeof init === "object") {
        for (const k of Object.keys(init)) this._l.push([k, String(init[k])]);
      }
      Object.defineProperty(this, "_l", { enumerable: false });
      Object.defineProperty(this, "_u", { enumerable: false, writable: true });
    }
    _sync() { if (this._u) this._u._setSearch(this.toString()); }
    get size() { return this._l.length; }
    append(k, v) { this._l.push([String(k), String(v)]); this._sync(); }
    delete(k) { this._l = this._l.filter(p => p[0] !== String(k)); this._sync(); }
    get(k) { const p = this._l.find(p => p[0] === String(k)); return p ? p[1] : null; }
    getAll(k) { return this._l.filter(p => p[0] === String(k)).map(p => p[1]); }
    has(k) { return this._l.some(p => p[0] === String(k)); }
    set(k, v) {
      k = String(k); v = String(v);
      const i = this._l.findIndex(p => p[0] === k);
      if (i < 0) this._l.push([k, v]);
      else { this._l[i][1] = v; this._l = this._l.filter((p, j) => j <= i || p[0] !== k); }
      this._sync();
    }
    sort() { this._l.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0)); this._sync(); }
    forEach(f, t) { for (const [k, v] of this._l) f.call(t, v, k, this); }
    keys() { return this._l.map(p => p[0])[Symbol.iterator](); }
    values() { return this._l.map(p => p[1])[Symbol.iterator](); }
    entries() { return this._l.map(p => [p[0], p[1]])[Symbol.iterator](); }
    [Symbol.iterator]() { return this.entries(); }
    toString() { return this._l.map(p => enc(p[0]) + "=" + enc(p[1])).join("&"); }
  }
  const SPECIAL = { "http:": "80", "https:": "443", "ftp:": "21", "ws:": "80", "wss:": "443", "file:": "" };
  const norm = path => {
    const out = [];
    const parts = path.split("/");
    parts.forEach((s, i) => {
      if (s === "..") { if (out.length > 1) out.pop(); if (i === parts.length - 1) out.push(""); }
      else if (s === ".") { if (i === parts.length - 1) out.push(""); }
      else out.push(s);
    });
    return out.join("/");
  };
  const RE = /^([a-zA-Z][a-zA-Z0-9+.-]*):(?:\/\/(?:([^\/?#@:]*)(?::([^\/?#@]*))?@)?(\[[^\]]*\]|[^\/?#:]*)(?::(\d*))?)?([^?#]*)(\?[^#]*)?(#.*)?$/;
  class URL {
    constructor(url, base) {
      url = String(url).trim();
      let m = RE.exec(url);
      if (!m) {
        if (base === undefined) throw new TypeError("Invalid URL");
        const b = new URL(base);
        let path, search = "", hash = "";
        const h = url.indexOf("#"); if (h >= 0) { hash = url.slice(h); url = url.slice(0, h); }
        const q = url.indexOf("?"); if (q >= 0) { search = url.slice(q); url = url.slice(0, q); }
        if (url.startsWith("//")) return new URL(b.protocol + url + search + hash);
        if (url === "") { path = b.pathname; if (q < 0) search = b.search; }
        else if (url[0] === "/") path = url;
        else path = b.pathname.slice(0, b.pathname.lastIndexOf("/") + 1) + url;
        return new URL(b.protocol + "//" + (b.username ? b.username + (b.password ? ":" + b.password : "") + "@" : "") + b.host + norm(path) + search + hash);
      }
      this._p = m[1].toLowerCase() + ":";
      this._user = m[2] || ""; this._pass = m[3] || "";
      this._host = (m[4] || "").toLowerCase();
      this._port = m[5] || "";
      if (SPECIAL[this._p] === this._port) this._port = "";
      let path = m[6] || "";
      if (this._p in SPECIAL) path = norm(path.startsWith("/") ? path : "/" + path);
      this._path = path; this._search = m[7] && m[7] !== "?" ? m[7] : ""; this._hash = m[8] && m[8] !== "#" ? m[8] : "";
      this._sp = new URLSearchParams(this._search);
      this._sp._u = this;
      for (const k of ["_p", "_user", "_pass", "_host", "_port", "_path", "_search", "_hash", "_sp"])
        Object.defineProperty(this, k, { enumerable: false, writable: true });
    }
    _setSearch(s) { this._search = s ? "?" + s : ""; }
    get protocol() { return this._p; }  set protocol(v) { this._p = String(v).replace(/:?$/, ":"); }
    get username() { return this._user; } set username(v) { this._user = String(v); }
    get password() { return this._pass; } set password(v) { this._pass = String(v); }
    get hostname() { return this._host; } set hostname(v) { this._host = String(v).toLowerCase(); }
    get port() { return this._port; }     set port(v) { v = String(v); this._port = SPECIAL[this._p] === v ? "" : v; }
    get host() { return this._host + (this._port ? ":" + this._port : ""); }
    set host(v) { const [h, p] = String(v).split(":"); this._host = h.toLowerCase(); this._port = p || ""; }
    get pathname() { return this._path; } set pathname(v) { v = String(v); this._path = v.startsWith("/") ? v : "/" + v; }
    get search() { return this._search; }
    set search(v) { v = String(v); this._search = v && v !== "?" ? (v[0] === "?" ? v : "?" + v) : ""; this._sp = new URLSearchParams(this._search); this._sp._u = this; }
    get hash() { return this._hash; } set hash(v) { v = String(v); this._hash = v && v !== "#" ? (v[0] === "#" ? v : "#" + v) : ""; }
    get searchParams() { return this._sp; }
    get origin() { return this._p in SPECIAL && this._p !== "file:" ? this._p + "//" + this.host : "null"; }
    get href() {
      const auth = this._user ? this._user + (this._pass ? ":" + this._pass : "") + "@" : "";
      const slashes = this._host || this._p in SPECIAL ? "//" : "";
      return this._p + slashes + auth + this.host + this._path + this._search + this._hash;
    }
    set href(v) { const u = new URL(v); for (const k of ["_p", "_user", "_pass", "_host", "_port", "_path", "_search", "_hash", "_sp"]) this[k] = u[k]; this._sp._u = this; }
    toString() { return this.href; }
    toJSON() { return this.href; }
    static canParse(u, b) { try { new URL(u, b); return true; } catch (e) { return false; } }
  }
  def("URLSearchParams", URLSearchParams);
  def("URL", URL);
})();
"""),
    "TextEncoder": (r"\bText(En|De)coder\b", r"""
(function () {
  const def = (n, v) => Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true });
  class TextEncoder {
    get encoding() { return "utf-8"; }
    encode(s = "") {
      const out = [];
      for (const ch of String(s)) {
        let c = ch.codePointAt(0);
        if (c >= 0xD800 && c <= 0xDFFF) c = 0xFFFD;
        if (c < 0x80) out.push(c);
        else if (c < 0x800) out.push(0xC0 | (c >> 6), 0x80 | (c & 63));
        else if (c < 0x10000) out.push(0xE0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
        else out.push(0xF0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
      }
      return typeof Uint8Array === "function" ? new Uint8Array(out) : out;
    }
    encodeInto(s, dest) { const b = this.encode(s); const n = Math.min(b.length, dest.length); for (let i = 0; i < n; i++) dest[i] = b[i]; return { read: s.length, written: n }; }
  }
  class TextDecoder {
    constructor(label = "utf-8") { this.encoding = String(label).toLowerCase(); }
    decode(bytes = []) {
      let s = "";
      if (typeof ArrayBuffer === "function" && bytes instanceof ArrayBuffer) bytes = new Uint8Array(bytes);
      else if (typeof ArrayBuffer === "function" && ArrayBuffer.isView(bytes) && !(bytes instanceof Uint8Array)) bytes = new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength);
      const b = Array.from(bytes);
      for (let i = 0; i < b.length;) {
        const c = b[i];
        let n = c < 0x80 ? 0 : c >= 0xF0 ? 3 : c >= 0xE0 ? 2 : c >= 0xC0 ? 1 : -1;
        if (n < 0 || i + n >= b.length + (n ? 0 : 1) && n) { s += "\uFFFD"; i++; continue; }
        let cp = n === 0 ? c : c & (0x3F >> n);
        let ok = true;
        for (let k = 1; k <= n; k++) { const x = b[i + k]; if ((x & 0xC0) !== 0x80) { ok = false; break; } cp = (cp << 6) | (x & 63); }
        if (!ok) { s += "\uFFFD"; i++; continue; }
        s += String.fromCodePoint(cp); i += n + 1;
      }
      return s;
    }
  }
  def("TextEncoder", TextEncoder);
  def("TextDecoder", TextDecoder);
})();
"""),
    "Intl": (r"\bIntl\b", r"""
(function () {
  const timeKeys = ["hour", "minute", "second", "timeStyle", "hour12", "hourCycle", "timeZoneName"];
  class NumberFormat {
    constructor(l, o) { this._l = l; this._o = o || {}; }
    format(n) { return Number(n).toLocaleString(this._l, this._o); }
    formatToParts(n) { return [{ type: "literal", value: this.format(n) }]; }
    resolvedOptions() { return Object.assign({ locale: Array.isArray(this._l) ? this._l[0] : this._l || "en-US" }, this._o); }
    static supportedLocalesOf(l) { return [].concat(l || []); }
  }
  class DateTimeFormat {
    constructor(l, o) { this._l = l; this._o = o || {}; }
    format(d) {
      d = d === undefined ? new Date() : new Date(d);
      const timey = timeKeys.some(k => k in this._o);
      return timey ? d.toLocaleString(this._l, this._o) : d.toLocaleDateString(this._l, this._o);
    }
    resolvedOptions() { return Object.assign({ locale: this._l || "en-US", timeZone: "UTC", calendar: "gregory" }, this._o); }
    static supportedLocalesOf(l) { return [].concat(l || []); }
  }
  class PluralRules {
    constructor(l, o) { this._o = o || {}; }
    select(n) {
      if (this._o.type === "ordinal") { const a = n % 10, b = n % 100; return a === 1 && b !== 11 ? "one" : a === 2 && b !== 12 ? "two" : a === 3 && b !== 13 ? "few" : "other"; }
      return n === 1 ? "one" : "other";
    }
  }
  class Collator {
    constructor(l, o) { this._l = l; this._o = o || {}; this.compare = (a, b) => String(a).localeCompare(String(b), this._l, this._o); }
  }
  class ListFormat {
    constructor(l, o) { this._o = o || {}; }
    format(list) {
      const a = Array.from(list), w = this._o.type === "disjunction" ? "or" : "and";
      return a.length < 3 ? a.join(" " + w + " ") : a.slice(0, -1).join(", ") + ", " + w + " " + a[a.length - 1];
    }
  }
  class RelativeTimeFormat {
    constructor(l, o) { this._o = o || {}; }
    format(v, unit) {
      unit = String(unit).replace(/s$/, ""); const n = Math.abs(v), u = n === 1 ? unit : unit + "s";
      if (this._o.numeric === "auto" && n <= 1) {
        if (unit === "day") return v === 0 ? "today" : v > 0 ? "tomorrow" : "yesterday";
      }
      return v < 0 || Object.is(v, -0) ? n + " " + u + " ago" : "in " + n + " " + u;
    }
  }
  Object.defineProperty(globalThis, "Intl", { value: { NumberFormat, DateTimeFormat, PluralRules, Collator, ListFormat, RelativeTimeFormat },
                                              writable: true, configurable: true });
})();
"""),
}
_JS_POLYFILL_RES = {name: _jsre.compile(pat) for name, (pat, _) in _JS_POLYFILLS.items()}

_JS_POLYFILLS["fetch"] = (r"\b(fetch|Response|Headers|Request|XMLHttpRequest)\b", r"""
(function () {
  const def = (n, v) => Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true });
  class Headers {
    constructor(init) { this._m = {}; if (init) for (const k of Object.keys(init instanceof Headers ? init._m : init)) this.set(k, (init instanceof Headers ? init._m : init)[k]); Object.defineProperty(this, "_m", { enumerable: false }); }
    get(k) { const v = this._m[String(k).toLowerCase()]; return v === undefined ? null : v; }
    set(k, v) { this._m[String(k).toLowerCase()] = String(v); }
    append(k, v) { k = String(k).toLowerCase(); this._m[k] = k in this._m ? this._m[k] + ", " + v : String(v); }
    has(k) { return String(k).toLowerCase() in this._m; }
    delete(k) { delete this._m[String(k).toLowerCase()]; }
    forEach(f) { for (const k of Object.keys(this._m)) f(this._m[k], k, this); }
    entries() { return Object.entries(this._m)[Symbol.iterator](); }
    keys() { return Object.keys(this._m)[Symbol.iterator](); }
    values() { return Object.values(this._m)[Symbol.iterator](); }
    [Symbol.iterator]() { return this.entries(); }
  }
  class Response {
    constructor(body = "", init = {}) {
      this._b = body == null ? "" : String(body); this.status = init.status === undefined ? 200 : init.status;
      this.statusText = init.statusText || ""; this.headers = new Headers(init.headers); this.url = init.url || "";
      this.ok = this.status >= 200 && this.status < 300; this.type = "basic"; this.redirected = false; this.bodyUsed = false;
      Object.defineProperty(this, "_b", { enumerable: false });
    }
    text() { this.bodyUsed = true; return Promise.resolve(this._b); }
    json() { this.bodyUsed = true; try { return Promise.resolve(JSON.parse(this._b)); } catch (e) { return Promise.reject(e); } }
    arrayBuffer() { return Promise.resolve(new TextEncoder().encode(this._b)); }
    blob() { this.bodyUsed = true; return Promise.resolve(typeof Blob === "function" ? new Blob([this._b], { type: this.headers.get("content-type") || "" }) : { size: this._b.length, type: this.headers.get("content-type") || "", text: () => Promise.resolve(this._b) }); }
    formData() { return Promise.resolve(new URLSearchParams(this._b)); }
    get body() { return null; }
    clone() { return new Response(this._b, this); }
    static json(d, init) { return new Response(JSON.stringify(d), init); }
  }
  function fetch(input, init = {}) {
    if (typeof Request === "function" && input instanceof Request) init = Object.assign({ method: input.method, headers: input.headers, body: input.body, signal: input.signal }, init);
    if (init.signal && init.signal.aborted) return Promise.reject(init.signal.reason || new DOMException("The user aborted a request.", "AbortError"));
    const url = typeof input === "string" ? input : input && input.url ? input.url : String(input);
    if (url.startsWith("blob:") && URL.__blobs && URL.__blobs.has(url)) {
      const blob = URL.__blobs.get(url);
      return blob.text().then(t => new Response(t, { status: 200, statusText: "OK", headers: { "content-type": blob.type }, url }));
    }
    let headers = init.headers instanceof Headers ? init.headers._m : init.headers || {};
    let body = init.body;
    if (body && typeof body === "object" && typeof body.entries === "function" && !(body instanceof URLSearchParams && false)) {
      body = new URLSearchParams(body).toString(); headers = Object.assign({ "Content-Type": "application/x-www-form-urlencoded" }, headers);
    }
    const r = __http(url, init.method || "GET", body, headers);
    if (r.error) return Promise.reject(new TypeError("Failed to fetch: " + r.statusText));
    return Promise.resolve(new Response(r.body, { status: r.status, statusText: r.statusText, headers: r.headers, url: r.url }));
  }
  class XMLHttpRequest {
    constructor() { this.readyState = 0; this.status = 0; this.responseText = ""; this.response = ""; this._h = {}; this._l = {}; }
    open(m, u) { this._m = m; this._u = u; this.readyState = 1; }
    setRequestHeader(k, v) { this._h[k] = v; }
    getResponseHeader(k) { return this._rh ? this._rh.get(k) : null; }
    getAllResponseHeaders() { return this._rh ? Object.entries(this._rh._m).map(e => e[0] + ": " + e[1]).join("\r\n") : ""; }
    addEventListener(t, f) { (this._l[t] = this._l[t] || []).push(f); }
    _fire(t) { const e = { type: t, target: this }; if (typeof this["on" + t] === "function") this["on" + t](e); (this._l[t] || []).forEach(f => f.call(this, e)); }
    send(body) {
      const r = __http(this._u, this._m || "GET", body, this._h);
      setTimeout(() => {
        if (r.error) { this.readyState = 4; this._fire("readystatechange"); this._fire("error"); return; }
        this.status = r.status; this.statusText = r.statusText; this.responseText = this.response = r.body; this.responseURL = r.url;
        this._rh = new Headers(r.headers); this.readyState = 4;
        this._fire("readystatechange"); this._fire("load"); this._fire("loadend");
      }, 0);
    }
    abort() {}
  }
  class Request {
    constructor(input, init = {}) {
      const src = input instanceof Request ? input : null;
      this.url = src ? src.url : String(input); this.method = String(init.method || (src && src.method) || "GET").toUpperCase();
      this.headers = new Headers(init.headers || (src && src.headers)); this.body = init.body !== undefined ? init.body : (src ? src.body : null);
      this.signal = init.signal || (src && src.signal) || null; this.credentials = init.credentials || "same-origin"; this.mode = init.mode || "cors";
      this.cache = init.cache || "default"; this.redirect = init.redirect || "follow"; this.referrer = init.referrer || "about:client";
    }
    clone() { return new Request(this); }
    text() { return Promise.resolve(this.body == null ? "" : String(this.body)); }
    json() { return this.text().then(JSON.parse); }
  }
  def("Headers", Headers); def("Response", Response); def("Request", Request); def("fetch", fetch); def("XMLHttpRequest", XMLHttpRequest);
})();
""")
_JS_POLYFILL_RES["fetch"] = _jsre.compile(_JS_POLYFILLS["fetch"][0])
_JS_POLYFILL_DEPENDS = {"fetch": ("URL", "TextEncoder")}


# ---- more web APIs, also installed on demand ------------------------------------------------------------------
_JS_POLYFILLS["DOMException"] = (r"\b(DOMException|MessageEvent|ErrorEvent|PromiseRejectionEvent|ProgressEvent|StorageEvent|HashChangeEvent|PopStateEvent|TouchEvent|WheelEvent|ClipboardEvent|DragEvent|AnimationEvent|TransitionEvent|DOMRect|DOMRectReadOnly|Option|postMessage|NodeList|HTMLCollection|DOMTokenList|DocumentFragment|SVGElement|NodeFilter|TreeWalker|XMLSerializer|Selection|Range|createRange|getSelection|createTreeWalker|createNodeIterator|reportError|Request)\b", r"""
(function () {
  const def = (n, v) => { if (!(n in globalThis)) Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true }); };
  const CODES = { IndexSizeError: 1, HierarchyRequestError: 3, WrongDocumentError: 4, InvalidCharacterError: 5, NoModificationAllowedError: 7,
    NotFoundError: 8, NotSupportedError: 9, InUseAttributeError: 10, InvalidStateError: 11, SyntaxError: 12, InvalidModificationError: 13,
    NamespaceError: 14, InvalidAccessError: 15, TypeMismatchError: 17, SecurityError: 18, NetworkError: 19, AbortError: 20, URLMismatchError: 21,
    QuotaExceededError: 22, TimeoutError: 23, InvalidNodeTypeError: 24, DataCloneError: 25 };
  class DOMException extends Error {
    constructor(message = "", name = "Error") {
      super(message);
      Object.defineProperty(this, "name", { value: String(name), configurable: true, writable: true });
      this.code = CODES[name] || 0;
    }
    static [Symbol.hasInstance](x) {
      for (let o = x !== null && typeof x === "object" ? Object.getPrototypeOf(x) : null; o; o = Object.getPrototypeOf(o)) if (o === DOMException.prototype) return true;
      return x instanceof Error && typeof x.name === "string" && x.name in CODES;
    }
  }
  def("DOMException", DOMException);

  const events = {
    MessageEvent: { data: null, origin: "", lastEventId: "", source: null, ports: [] },
    ErrorEvent: { message: "", filename: "", lineno: 0, colno: 0, error: null },
    PromiseRejectionEvent: { promise: null, reason: undefined },
    ProgressEvent: { lengthComputable: false, loaded: 0, total: 0 },
    StorageEvent: { key: null, oldValue: null, newValue: null, url: "", storageArea: null },
    HashChangeEvent: { oldURL: "", newURL: "" }, PopStateEvent: { state: null },
    TouchEvent: { touches: [], targetTouches: [], changedTouches: [] },
    WheelEvent: { deltaX: 0, deltaY: 0, deltaZ: 0, deltaMode: 0 }, ClipboardEvent: { clipboardData: null },
    DragEvent: { dataTransfer: null }, AnimationEvent: { animationName: "", elapsedTime: 0, pseudoElement: "" },
    TransitionEvent: { propertyName: "", elapsedTime: 0, pseudoElement: "" },
  };
  for (const name of Object.keys(events)) {
    const fields = events[name];
    const C = class extends Event {
      constructor(type, init = {}) { super(type, init); for (const k in fields) this[k] = k in init ? init[k] : fields[k]; }
    };
    try { Object.defineProperty(C, "name", { value: name }); } catch (e) {}
    def(name, C);
  }

  class DOMRectReadOnly {
    constructor(x = 0, y = 0, width = 0, height = 0) { this.x = x; this.y = y; this.width = width; this.height = height; }
    get left() { return Math.min(this.x, this.x + this.width); } get right() { return Math.max(this.x, this.x + this.width); }
    get top() { return Math.min(this.y, this.y + this.height); } get bottom() { return Math.max(this.y, this.y + this.height); }
    toJSON() { return { x: this.x, y: this.y, width: this.width, height: this.height, top: this.top, right: this.right, bottom: this.bottom, left: this.left }; }
    static fromRect(r = {}) { return new DOMRectReadOnly(r.x, r.y, r.width, r.height); }
  }
  def("DOMRectReadOnly", DOMRectReadOnly); def("DOMRect", class DOMRect extends DOMRectReadOnly {});

  def("Option", function Option(text, value, defaultSelected, selected) {
    const o = document.createElement("option");
    if (text !== undefined) o.textContent = String(text);
    if (value !== undefined) o.setAttribute("value", String(value));
    if (defaultSelected) o.setAttribute("selected", "");
    if (selected) o.selected = true;
    return o;
  });
  const iface = (name, test) => {
    const C = function () { throw new TypeError("Illegal constructor"); };
    Object.defineProperty(C, Symbol.hasInstance, { value: test });
    def(name, C);
  };
  const obj = x => x !== null && typeof x === "object";
  iface("NodeList", x => obj(x) && ((typeof x.item === "function" && typeof x.length === "number") || (Array.isArray(x) && x.every(n => n && typeof n === "object" && n.nodeType))));
  iface("HTMLCollection", x => obj(x) && typeof x.length === "number" && typeof x.item === "function" && !Array.isArray(x));
  iface("DOMTokenList", x => obj(x) && typeof x.contains === "function" && typeof x.toggle === "function");
  iface("DocumentFragment", x => obj(x) && (x.nodeType === 11 || String(x.nodeName).toLowerCase() === "#document-fragment"));
  iface("SVGElement", x => obj(x) && x.nodeType === 1 && x.namespaceURI === "http://www.w3.org/2000/svg");
  iface("Storage", x => x === globalThis.localStorage || x === globalThis.sessionStorage);
  iface("History", x => x === globalThis.history); iface("Location", x => x === globalThis.location);
  iface("Navigator", x => x === globalThis.navigator); iface("Window", x => x === globalThis);
  iface("Performance", x => x === globalThis.performance);
  def("NodeFilter", { FILTER_ACCEPT: 1, FILTER_REJECT: 2, FILTER_SKIP: 3, SHOW_ALL: 0xFFFFFFFF, SHOW_ELEMENT: 1, SHOW_ATTRIBUTE: 2, SHOW_TEXT: 4,
    SHOW_CDATA_SECTION: 8, SHOW_COMMENT: 128, SHOW_DOCUMENT: 256, SHOW_DOCUMENT_TYPE: 512, SHOW_DOCUMENT_FRAGMENT: 1024 });

  class TreeWalker {
    constructor(root, what = 0xFFFFFFFF, filter = null) { this.root = root; this.whatToShow = what; this.filter = filter; this.currentNode = root; }
    _ok(n) {
      const bit = n.nodeType === 1 ? 1 : n.nodeType === 3 ? 4 : n.nodeType === 8 ? 128 : 0;
      if (!(this.whatToShow & bit)) return 3;
      const f = this.filter; if (!f) return 1;
      return (typeof f === "function" ? f(n) : f.acceptNode(n)) || 1;
    }
    _next(n, skipChildren) {
      for (;;) {
        if (!skipChildren && n.firstChild) n = n.firstChild;
        else { while (n && n !== this.root && !n.nextSibling) n = n.parentNode; if (!n || n === this.root) return null; n = n.nextSibling; }
        skipChildren = false;
        const r = this._ok(n);
        if (r === 1) return n;
        if (r === 2) skipChildren = true;
      }
    }
    nextNode() { const n = this._next(this.currentNode, false); if (n) this.currentNode = n; return n; }
    firstChild() { for (let c = this.currentNode.firstChild; c; c = c.nextSibling) if (this._ok(c) === 1) { this.currentNode = c; return c; } return null; }
    parentNode() { const p = this.currentNode !== this.root ? this.currentNode.parentNode : null; if (p) this.currentNode = p; return p; }
    nextSibling() { for (let c = this.currentNode.nextSibling; c; c = c.nextSibling) if (this._ok(c) === 1) { this.currentNode = c; return c; } return null; }
  }
  class NodeIterator extends TreeWalker { constructor(r, w, f) { super(r, w, f); this.referenceNode = r; this._started = false; }
    nextNode() { if (!this._started) { this._started = true; if (this._ok(this.root) === 1) return this.root; } return super.nextNode(); } }
  def("TreeWalker", TreeWalker); def("NodeIterator", NodeIterator);
  try { document.createTreeWalker = (r, w, f) => new TreeWalker(r, w, f); document.createNodeIterator = (r, w, f) => new NodeIterator(r, w, f); } catch (e) {}
  def("XMLSerializer", class XMLSerializer { serializeToString(n) { return n.nodeType === 3 ? n.textContent : n.outerHTML !== undefined ? n.outerHTML : ""; } });
  def("reportError", e => console.error(e && e.stack || e));
  globalThis.postMessage = function postMessage(data, targetOrigin) {          // the built-in one does nothing: deliver a real message event
    setTimeout(() => globalThis.dispatchEvent(new MessageEvent("message", { data: typeof structuredClone === "function" ? structuredClone(data) : data, origin: location.origin, source: globalThis })), 0);
  };

  class Range {
    constructor() { this.startContainer = this.endContainer = this.commonAncestorContainer = document; this.startOffset = this.endOffset = 0; this.collapsed = true; }
    setStart(n, o) { this.startContainer = n; this.startOffset = o; this.collapsed = false; } setEnd(n, o) { this.endContainer = n; this.endOffset = o; this.collapsed = false; }
    selectNode(n) { this.startContainer = this.endContainer = n.parentNode || n; this.collapsed = false; }
    selectNodeContents(n) { this.startContainer = this.endContainer = n; this.collapsed = false; }
    collapse() { this.collapsed = true; } cloneRange() { return Object.assign(new Range(), this); } detach() {} deleteContents() {}
    getBoundingClientRect() { return new DOMRect(); } getClientRects() { return []; } toString() { return ""; }
    createContextualFragment(html) { const t = document.createElement("template"); t.innerHTML = html; return t.content; }
    static get START_TO_START() { return 0; }
  }
  class Selection {
    constructor() { this.rangeCount = 0; this.anchorNode = this.focusNode = null; this.anchorOffset = this.focusOffset = 0; this.isCollapsed = true; this.type = "None"; }
    toString() { return ""; } removeAllRanges() {} addRange() {} getRangeAt() { return new Range(); } collapse() {} empty() {} selectAllChildren() {} containsNode() { return false; }
  }
  def("Range", Range); def("Selection", Selection);
  const sel = new Selection();
  try { globalThis.getSelection = () => sel; document.getSelection = () => sel; document.createRange = () => new Range(); } catch (e) {}
})();
""")
_JS_POLYFILLS["EventTarget"] = (r"\b(EventTarget|AbortController|AbortSignal|MessageChannel|MessagePort|BroadcastChannel|FileReader|WebSocket|EventSource|Worker|SharedWorker|indexedDB|IDBFactory|IDBKeyRange|Notification)\b", r"""
(function () {
  const def = (n, v) => Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true });
  const LISTENERS = Symbol("listeners");
  const registry = t => { if (!t[LISTENERS]) Object.defineProperty(t, LISTENERS, { value: new Map(), enumerable: false }); return t[LISTENERS]; };
  class EventTarget {
    addEventListener(type, fn, opts) {
      if (!fn) return;
      const capture = typeof opts === "boolean" ? opts : !!(opts && opts.capture);
      const once = !!(opts && typeof opts === "object" && opts.once);
      const signal = opts && typeof opts === "object" ? opts.signal : null;
      if (signal && signal.aborted) return;
      const map = registry(this);
      let list = map.get(type); if (!list) map.set(type, list = []);
      if (list.some(r => r.fn === fn && r.capture === capture)) return;
      list.push({ fn, capture, once });
      if (signal) signal.addEventListener("abort", () => this.removeEventListener(type, fn, opts), { once: true });
    }
    removeEventListener(type, fn, opts) {
      const capture = typeof opts === "boolean" ? opts : !!(opts && opts.capture);
      const list = registry(this).get(type); if (!list) return;
      const i = list.findIndex(r => r.fn === fn && r.capture === capture); if (i >= 0) list.splice(i, 1);
    }
    dispatchEvent(ev) {
      try { Object.defineProperty(ev, "target", { value: this, configurable: true }); Object.defineProperty(ev, "currentTarget", { value: this, configurable: true }); } catch (e) {}
      for (const r of (registry(this).get(ev.type) || []).slice()) {
        if (r.once) this.removeEventListener(ev.type, r.fn, r.capture);
        try { typeof r.fn === "function" ? r.fn.call(this, ev) : r.fn.handleEvent(ev); } catch (err) { console.error(err); }
      }
      const h = this["on" + ev.type];
      if (typeof h === "function") { try { h.call(this, ev); } catch (err) { console.error(err); } }
      return !ev.defaultPrevented;
    }
  }
  def("EventTarget", EventTarget);

  class AbortSignal extends EventTarget {
    constructor() { super(); this.aborted = false; this.reason = undefined; this.onabort = null; }
    throwIfAborted() { if (this.aborted) throw this.reason; }
    _abort(reason) {
      if (this.aborted) return;
      this.aborted = true;
      this.reason = reason === undefined ? new DOMException("signal is aborted without reason", "AbortError") : reason;
      this.dispatchEvent(new Event("abort"));
    }
    static abort(reason) { const s = new AbortSignal(); s._abort(reason); return s; }
    static timeout(ms) { const s = new AbortSignal(); setTimeout(() => s._abort(new DOMException("The operation timed out.", "TimeoutError")), ms); return s; }
    static any(signals) {
      const s = new AbortSignal();
      for (const x of signals) { if (x.aborted) { s._abort(x.reason); break; } x.addEventListener("abort", () => s._abort(x.reason), { once: true }); }
      return s;
    }
  }
  class AbortController { constructor() { this.signal = new AbortSignal(); } abort(reason) { this.signal._abort(reason); } }
  def("AbortSignal", AbortSignal); def("AbortController", AbortController);

  class MessagePort extends EventTarget {
    constructor() { super(); this.onmessage = null; this._other = null; this._closed = false; }
    postMessage(data) {
      const to = this._other; if (!to || this._closed) return;
      const copy = typeof structuredClone === "function" ? structuredClone(data) : data;
      setTimeout(() => to.dispatchEvent(new MessageEvent("message", { data: copy })), 0);
    }
    start() {} close() { this._closed = true; }
  }
  class MessageChannel { constructor() { this.port1 = new MessagePort(); this.port2 = new MessagePort(); this.port1._other = this.port2; this.port2._other = this.port1; } }
  def("MessagePort", MessagePort); def("MessageChannel", MessageChannel);
  const channels = new Map();
  class BroadcastChannel extends EventTarget {
    constructor(name) { super(); this.name = String(name); this.onmessage = null; if (!channels.has(this.name)) channels.set(this.name, new Set()); channels.get(this.name).add(this); }
    postMessage(data) {
      for (const c of channels.get(this.name)) if (c !== this) setTimeout(() => c.dispatchEvent(new MessageEvent("message", { data: structuredClone(data) })), 0);
    }
    close() { channels.get(this.name).delete(this); }
  }
  def("BroadcastChannel", BroadcastChannel);

  const unsupported = (what, closeCode) => {
    const C = class extends EventTarget {
      constructor(url) {
        super(); this.url = String(url); this.readyState = 0; this.onopen = this.onerror = this.onclose = this.onmessage = null;
        this.protocol = ""; this.extensions = ""; this.bufferedAmount = 0; this.binaryType = "blob";
        setTimeout(() => {
          this.readyState = 2;
          this.dispatchEvent(new Event("error"));
          const c = new Event("close"); c.code = closeCode; c.reason = what + " are not supported by this browser"; c.wasClean = false;
          this.dispatchEvent(c);
        }, 0);
      }
      send() { throw new DOMException(what + " are not supported", "InvalidStateError"); }
      close() { this.readyState = 2; }
    };
    C.CONNECTING = 0; C.OPEN = 1; C.CLOSING = 2; C.CLOSED = 3;
    return C;
  };
  def("WebSocket", unsupported("WebSockets", 1006)); def("EventSource", unsupported("Server-sent events", 1006));
  class Worker extends EventTarget {
    constructor(url) { super(); this.onmessage = this.onerror = null; setTimeout(() => { const e = new Event("error"); e.message = "Web Workers are not supported by this browser"; this.dispatchEvent(e); }, 0); }
    postMessage() {} terminate() {}
  }
  def("Worker", Worker); def("SharedWorker", Worker);
  const failing = what => {
    const r = new EventTarget(); r.readyState = "pending"; r.result = undefined; r.onerror = r.onsuccess = r.onupgradeneeded = r.onblocked = null;
    setTimeout(() => { r.readyState = "done"; r.error = new DOMException(what + " is not supported by this browser", "NotSupportedError"); r.dispatchEvent(new Event("error")); }, 0);
    return r;
  };
  class Notification extends EventTarget {
    constructor(title, opts) { super(); this.title = String(title); Object.assign(this, opts || {}); this.onclick = this.onerror = this.onclose = this.onshow = null;
      setTimeout(() => this.dispatchEvent(new Event("error")), 0); }
    close() {}
    static requestPermission(cb) { const p = Promise.resolve("denied"); if (typeof cb === "function") p.then(cb); return p; }
    static get permission() { return "denied"; }
    static get maxActions() { return 0; }
  }
  def("Notification", Notification);
  def("indexedDB", { open: () => failing("IndexedDB"), deleteDatabase: () => failing("IndexedDB"), databases: () => Promise.resolve([]), cmp: (a, b) => (a < b ? -1 : a > b ? 1 : 0) });
  def("IDBFactory", function IDBFactory() {}); def("IDBKeyRange", { bound: (a, b) => ({ lower: a, upper: b }), only: a => ({ lower: a, upper: a }) });
})();
""")
_JS_POLYFILLS["Blob"] = (r"\b(Blob|File|FileReader|createObjectURL|revokeObjectURL)\b", r"""
(function () {
  const def = (n, v) => Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true });
  const bytesOf = p => {
    if (typeof p === "string") return new TextEncoder().encode(p);
    if (p instanceof Blob) return p._b;
    if (p instanceof ArrayBuffer) return new Uint8Array(p);
    if (ArrayBuffer.isView(p)) return new Uint8Array(p.buffer, p.byteOffset, p.byteLength);
    return new TextEncoder().encode(String(p));
  };
  class Blob {
    constructor(parts = [], opts = {}) {
      const chunks = Array.from(parts, bytesOf);
      let total = 0; for (const c of chunks) total += c.length;
      const all = new Uint8Array(total); let at = 0;
      for (const c of chunks) { all.set(c, at); at += c.length; }
      Object.defineProperty(this, "_b", { value: all, enumerable: false });
      this.size = total; this.type = String(opts.type || "").toLowerCase();
    }
    slice(start = 0, end = this.size, type = "") { return new Blob([this._b.slice(start < 0 ? Math.max(this.size + start, 0) : start, end < 0 ? this.size + end : end)], { type }); }
    text() { return Promise.resolve(new TextDecoder().decode(this._b)); }
    arrayBuffer() { return Promise.resolve(this._b.slice().buffer); }
    bytes() { return Promise.resolve(this._b.slice()); }
  }
  class File extends Blob {
    constructor(parts, name, opts = {}) { super(parts, opts); this.name = String(name); this.lastModified = opts.lastModified !== undefined ? opts.lastModified : Date.now(); }
  }
  const b64 = bytes => { let s = ""; for (let i = 0; i < bytes.length; i += 8192) s += String.fromCharCode.apply(null, Array.from(bytes.subarray(i, i + 8192))); return btoa(s); };
  class FileReader extends EventTarget {
    constructor() { super(); this.readyState = 0; this.result = null; this.error = null; this.onload = this.onerror = this.onloadend = this.onloadstart = this.onprogress = null; }
    _run(blob, make) {
      this.readyState = 1; this.dispatchEvent(new ProgressEvent("loadstart"));
      setTimeout(() => {
        try { this.result = make(blob); this.readyState = 2; this.dispatchEvent(new ProgressEvent("load", { loaded: blob.size, total: blob.size, lengthComputable: true })); }
        catch (e) { this.error = e; this.readyState = 2; this.dispatchEvent(new ProgressEvent("error")); }
        this.dispatchEvent(new ProgressEvent("loadend"));
      }, 0);
    }
    readAsText(b) { this._run(b, x => new TextDecoder().decode(x._b)); }
    readAsArrayBuffer(b) { this._run(b, x => x._b.slice().buffer); }
    readAsBinaryString(b) { this._run(b, x => { let s = ""; for (const c of x._b) s += String.fromCharCode(c); return s; }); }
    readAsDataURL(b) { this._run(b, x => "data:" + (x.type || "application/octet-stream") + ";base64," + b64(x._b)); }
    abort() {}
  }
  def("Blob", Blob); def("File", File); def("FileReader", FileReader);
  const store = new Map();
  URL.createObjectURL = blob => { const u = "blob:" + (location.origin !== "null" ? location.origin : "null") + "/" + crypto_id(); store.set(u, blob); return u; };
  URL.revokeObjectURL = u => { store.delete(u); };
  Object.defineProperty(URL, "__blobs", { value: store, enumerable: false });
  function crypto_id() { return "xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx".replace(/[xy]/g, c => { const r = Math.random() * 16 | 0; return (c === "x" ? r : (r & 3 | 8)).toString(16); }); }
})();
""")
_JS_POLYFILLS["crypto"] = (r"\bcrypto\b", r"""
(function () {
  const subtle = {
    digest(alg, data) { try { return Promise.resolve(__digest(typeof alg === "string" ? alg : alg.name, data)); } catch (e) { return Promise.reject(e); } },
  };
  const c = {
    getRandomValues(a) { if (!ArrayBuffer.isView(a)) throw new TypeError("The data argument must be an integer-type TypedArray"); return __urandom(a); },
    randomUUID() {
      const b = new Uint8Array(16); __urandom(b); b[6] = (b[6] & 0x0f) | 0x40; b[8] = (b[8] & 0x3f) | 0x80;
      const h = Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
      return h.slice(0, 8) + "-" + h.slice(8, 12) + "-" + h.slice(12, 16) + "-" + h.slice(16, 20) + "-" + h.slice(20);
    },
    subtle,
  };
  Object.defineProperty(globalThis, "crypto", { value: c, writable: true, configurable: true });
})();
""")
_JS_POLYFILLS["performance"] = (r"\b(performance\s*\.\s*(mark|measure|getEntries\w*|clear\w+|timeOrigin|toJSON)|requestIdleCallback|cancelIdleCallback|PerformanceObserver)\b", r"""
(function () {
  const p = globalThis.performance, entries = [];
  const add = (k, v) => { if (!(k in p)) try { Object.defineProperty(p, k, { value: v, writable: true, configurable: true }); } catch (e) { p[k] = v; } };
  const at = n => { const e = entries.filter(x => x.name === n).pop(); return e ? e.startTime : 0; };
  add("timeOrigin", Date.now() - p.now());
  add("mark", (name, o) => { const e = { name, entryType: "mark", startTime: p.now(), duration: 0, detail: o && o.detail || null }; entries.push(e); return e; });
  add("measure", (name, a, b) => { const s = typeof a === "string" ? at(a) : 0, t = typeof b === "string" ? at(b) : p.now(); const m = { name, entryType: "measure", startTime: s, duration: t - s }; entries.push(m); return m; });
  add("getEntries", () => entries.slice());
  add("getEntriesByName", n => entries.filter(e => e.name === n));
  add("getEntriesByType", t => entries.filter(e => e.entryType === t));
  add("clearMarks", n => { for (let i = entries.length - 1; i >= 0; i--) if (entries[i].entryType === "mark" && (!n || entries[i].name === n)) entries.splice(i, 1); });
  add("clearMeasures", n => { for (let i = entries.length - 1; i >= 0; i--) if (entries[i].entryType === "measure" && (!n || entries[i].name === n)) entries.splice(i, 1); });
  add("toJSON", () => ({ timeOrigin: p.timeOrigin }));
  if (!globalThis.requestIdleCallback) {
    globalThis.requestIdleCallback = cb => setTimeout(() => cb({ didTimeout: false, timeRemaining: () => 50 }), 1);
    globalThis.cancelIdleCallback = id => clearTimeout(id);
  }
  if (!globalThis.PerformanceObserver) globalThis.PerformanceObserver = class PerformanceObserver { constructor(cb) { this.cb = cb; } observe() {} disconnect() {} takeRecords() { return []; } static get supportedEntryTypes() { return ["mark", "measure"]; } };
})();
""")
_JS_POLYFILLS["navigator"] = (r"\bnavigator\s*(\.\s*(clipboard|permissions|geolocation|mediaDevices|sendBeacon|serviceWorker|storage|connection|userAgentData|doNotTrack|plugins|mimeTypes|javaEnabled|vibrate|canShare|share|getBattery)\b|\[)", r"""
(function () {
  const n = navigator, add = (k, v) => { if (!(k in n)) try { Object.defineProperty(n, k, { value: v, writable: true, configurable: true }); } catch (e) { n[k] = v; } };
  let clip = "";
  add("clipboard", { writeText(t) { clip = String(t); return Promise.resolve(); }, readText() { return Promise.resolve(clip); }, write() { return Promise.resolve(); }, read() { return Promise.resolve([]); } });
  add("permissions", { query(d) { return Promise.resolve({ name: d && d.name, state: "denied", onchange: null, addEventListener() {} }); } });
  add("geolocation", { getCurrentPosition(ok, err) { setTimeout(() => err && err({ code: 1, message: "User denied Geolocation" }), 0); }, watchPosition(ok, err) { setTimeout(() => err && err({ code: 1, message: "User denied Geolocation" }), 0); return 0; }, clearWatch() {} });
  add("mediaDevices", { getUserMedia() { return Promise.reject(new DOMException("Permission denied", "NotAllowedError")); }, enumerateDevices() { return Promise.resolve([]); }, addEventListener() {} });
  add("sendBeacon", (url, data) => { try { fetch(url, { method: "POST", body: data }); return true; } catch (e) { return false; } });
  add("serviceWorker", { register() { return Promise.reject(new DOMException("Service workers are not supported by this browser", "SecurityError")); }, ready: new Promise(() => {}), getRegistrations() { return Promise.resolve([]); }, controller: null, addEventListener() {} });
  add("storage", { estimate() { return Promise.resolve({ usage: 0, quota: 1073741824 }); }, persist() { return Promise.resolve(false); }, persisted() { return Promise.resolve(false); } });
  add("connection", { effectiveType: "4g", downlink: 10, rtt: 50, saveData: false, addEventListener() {} });
  add("userAgentData", { brands: [], mobile: false, platform: "", getHighEntropyValues() { return Promise.resolve({}); } });
  add("doNotTrack", null); add("plugins", []); add("mimeTypes", []); add("pdfViewerEnabled", false);
  add("javaEnabled", () => false); add("vibrate", () => false); add("canShare", () => false);
  add("share", () => Promise.reject(new DOMException("Share is not supported", "NotAllowedError")));
  add("getBattery", () => Promise.resolve({ charging: true, level: 1, chargingTime: 0, dischargingTime: Infinity, addEventListener() {} }));
})();
""")
_JS_POLYFILLS["CSS"] = (r"\b(CSS|CSSStyleSheet|CSSRule|adoptedStyleSheets)\b", r"""
(function () {
  const escape = value => {
    const s = String(value), len = s.length, first = s.charCodeAt(0); let out = "";
    for (let i = 0; i < len; i++) {
      const c = s.charCodeAt(i);
      if (c === 0) { out += "\uFFFD"; continue; }
      if ((c >= 1 && c <= 0x1f) || c === 0x7f || (i === 0 && c >= 48 && c <= 57) || (i === 1 && c >= 48 && c <= 57 && first === 45)) { out += "\\" + c.toString(16) + " "; continue; }
      if (i === 0 && len === 1 && c === 45) { out += "\\" + s.charAt(i); continue; }
      if (c >= 0x80 || c === 45 || c === 95 || (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122)) { out += s.charAt(i); continue; }
      out += "\\" + s.charAt(i);
    }
    return out;
  };
  const CSS = { escape, supports(a, b) { return b !== undefined ? true : /^\s*\(?\s*[\w-]+\s*:/.test(String(a)) || /^\s*\(/.test(String(a)); }, registerProperty() {},
    px: v => ({ value: v, unit: "px" }), em: v => ({ value: v, unit: "em" }), percent: v => ({ value: v, unit: "percent" }), number: v => ({ value: v, unit: "number" }) };
  if (!("CSS" in globalThis)) Object.defineProperty(globalThis, "CSS", { value: CSS, writable: true, configurable: true });
  class CSSStyleSheet { constructor() { this.cssRules = []; this.rules = this.cssRules; this.disabled = false; }
    insertRule(r, i = 0) { this.cssRules.splice(i, 0, { cssText: r }); return i; } deleteRule(i) { this.cssRules.splice(i, 1); } replaceSync() {} replace() { return Promise.resolve(this); } }
  if (!("CSSStyleSheet" in globalThis)) Object.defineProperty(globalThis, "CSSStyleSheet", { value: CSSStyleSheet, writable: true, configurable: true });
  try { if (!("adoptedStyleSheets" in document)) document.adoptedStyleSheets = []; } catch (e) {}
})();
""")
_JS_POLYFILLS["Image"] = (r"\b(Image|Audio|customElements|HTMLUnknownElement)\b", r"""
(function () {
  const def = (n, v) => { if (!(n in globalThis)) Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true }); };
  def("Image", function Image(w, h) { const i = document.createElement("img"); if (w !== undefined) i.setAttribute("width", w); if (h !== undefined) i.setAttribute("height", h); return i; });
  def("Audio", function Audio(src) { const a = document.createElement("audio"); if (src !== undefined) a.setAttribute("src", src); return a; });
  const registry = new Map(), waiting = new Map();
  const upgrade = (name, ctor) => {
    for (const el of document.querySelectorAll(name)) {
      try {
        Object.setPrototypeOf(el, ctor.prototype);
        if (typeof el.connectedCallback === "function") el.connectedCallback();
        const watched = ctor.observedAttributes || [];
        for (const a of watched) if (el.hasAttribute(a) && typeof el.attributeChangedCallback === "function") el.attributeChangedCallback(a, null, el.getAttribute(a));
      } catch (e) {}
    }
  };
  def("customElements", {
    define(name, ctor, opts) {
      if (!/^[a-z][.0-9_a-z-]*-[.0-9_a-z-]*$/.test(name)) throw new DOMException("'" + name + "' is not a valid custom element name", "SyntaxError");
      if (registry.has(name)) throw new DOMException("the name '" + name + "' has already been used with this registry", "NotSupportedError");
      registry.set(name, ctor);
      upgrade(name, ctor);
      const w = waiting.get(name); if (w) w.forEach(r => r(ctor));
    },
    get(name) { return registry.get(name); },
    getName(ctor) { for (const [k, v] of registry) if (v === ctor) return k; return null; },
    whenDefined(name) { return registry.has(name) ? Promise.resolve(registry.get(name)) : new Promise(r => { if (!waiting.has(name)) waiting.set(name, []); waiting.get(name).push(r); }); },
    upgrade(root) { for (const [n, c] of registry) upgrade(n, c); },
  });
})();
""")
_JS_POLYFILLS["DOMParser"] = (r"\bDOMParser\b", r"""
(function () {
  class DOMParser {
    parseFromString(str, type) {
      const root = __parse_html(String(str));
      const q = (s) => root.querySelector(s);
      const doc = {
        nodeType: 9, nodeName: "#document", contentType: String(type), readyState: "complete", URL: "about:blank", characterSet: "UTF-8", defaultView: null,
        documentElement: root, childNodes: [root], children: [root], firstChild: root, firstElementChild: root,
        get body() { return q("body"); }, get head() { return q("head"); },
        get title() { const t = q("title"); return t ? t.textContent : ""; },
        querySelector: s => root.querySelector(s), querySelectorAll: s => root.querySelectorAll(s),
        getElementById: id => root.querySelector('[id="' + String(id).replace(/"/g, '\\"') + '"]'),
        getElementsByTagName: t => root.getElementsByTagName(t), getElementsByClassName: c => root.getElementsByClassName(c),
        createElement: t => document.createElement(t), createTextNode: t => document.createTextNode(t),
        contains: n => root.contains(n), textContent: null,
      };
      return doc;
    }
  }
  Object.defineProperty(globalThis, "DOMParser", { value: DOMParser, writable: true, configurable: true });
})();
""")
_JS_POLYFILLS["fromAsync"] = (r"\b(fromAsync|Promise\s*\.\s*try)\b", r"""
(function () {
  if (!Array.fromAsync) Object.defineProperty(Array, "fromAsync", { writable: true, configurable: true, value: async function fromAsync(src, fn, th) {
    const out = [];
    if (src && src[Symbol.asyncIterator]) { for await (const x of src) out.push(fn ? await fn.call(th, x, out.length) : x); }
    else { for (const x of Array.from(src)) { const v = await x; out.push(fn ? await fn.call(th, v, out.length) : v); } }
    return out;
  } });
  if (!Promise.try) Object.defineProperty(Promise, "try", { writable: true, configurable: true, value: function (fn, ...args) { return new Promise(res => res(fn(...args))); } });
})();
""")
for _name in ("DOMException", "EventTarget", "Blob", "crypto", "performance", "navigator", "CSS", "Image", "DOMParser", "fromAsync"):
    _JS_POLYFILL_RES[_name] = _jsre.compile(_JS_POLYFILLS[_name][0])
# Interfaces and properties that scripts use without checking (found on reddit's login page), loaded only when a script mentions one.
_JS_POLYFILLS["stubs"] = (r"""\b(CharacterData|Comment|Attr|NamedNodeMap|ShadowRoot|HTMLLinkElement|HTMLTemplateElement|HTMLCanvasElement|HTMLVideoElement|HTMLAudioElement|HTMLMediaElement|HTMLIFrameElement|HTMLSlotElement|SVGSVGElement|CSSStyleDeclaration|CSSStyleRule|StyleSheet|MediaQueryList|CustomElementRegistry|Screen|PerformanceEntry|SubtleCrypto|FileList|ServiceWorker|ElementInternals|DOMPoint|DOMPointReadOnly|PointerEvent|ToggleEvent|visualViewport)\b|\.\s*(domain|orientation|fonts|styleSheets|implementation|scrollingElement|fullscreenElement|timing|memory|opener|product|deviceMemory)\b|\bIntl\s*\.\s*(Segmenter|Locale|DisplayNames|supportedValuesOf)\b""", r"""
(function () {
  const def = (n, v) => Object.defineProperty(globalThis, n, { value: v, writable: true, configurable: true });
  const iface = (name, test) => {
    if (typeof globalThis[name] !== "undefined") return;
    const C = function () { throw new TypeError("Illegal constructor"); };
    Object.defineProperty(C, Symbol.hasInstance, { value: test });
    def(name, C);
  };
  const obj = x => x !== null && typeof x === "object";
  const el = (x, tag) => obj(x) && x.nodeType === 1 && String(x.localName || x.tagName).toLowerCase() === tag;
  iface("CharacterData", x => obj(x) && (x.nodeType === 3 || x.nodeType === 4 || x.nodeType === 7 || x.nodeType === 8));   // Text, CDATA, instruction, Comment
  iface("Comment", x => obj(x) && x.nodeType === 8);
  iface("Attr", x => obj(x) && x.nodeType === 2);
  iface("NamedNodeMap", x => obj(x) && typeof x.getNamedItem === "function");
  iface("ShadowRoot", x => obj(x) && x.nodeType === 11 && !!x.host);
  iface("HTMLLinkElement", x => el(x, "link")); iface("HTMLTemplateElement", x => el(x, "template")); iface("HTMLCanvasElement", x => el(x, "canvas"));
  iface("HTMLVideoElement", x => el(x, "video")); iface("HTMLAudioElement", x => el(x, "audio")); iface("HTMLMediaElement", x => el(x, "video") || el(x, "audio"));
  iface("HTMLIFrameElement", x => el(x, "iframe")); iface("HTMLSlotElement", x => el(x, "slot")); iface("HTMLUnknownElement", x => false);
  iface("SVGSVGElement", x => el(x, "svg"));
  iface("CSSStyleDeclaration", x => obj(x) && typeof x.getPropertyValue === "function" && typeof x.setProperty === "function");
  iface("CSSRule", x => obj(x) && typeof x.cssText === "string" && "parentStyleSheet" in x);
  iface("CSSStyleRule", x => obj(x) && typeof x.selectorText === "string");
  iface("StyleSheet", x => obj(x) && ("cssRules" in x || "disabled" in x) && "type" in x);
  iface("MediaQueryList", x => obj(x) && typeof x.matches === "boolean" && typeof x.media === "string");
  iface("CustomElementRegistry", x => !!x && x === globalThis.customElements);
  iface("Screen", x => !!x && x === globalThis.screen);
  iface("PerformanceEntry", x => obj(x) && typeof x.entryType === "string" && typeof x.startTime === "number");
  iface("SubtleCrypto", x => !!globalThis.crypto && x === globalThis.crypto.subtle);
  iface("FileList", x => false); iface("ServiceWorker", x => false); iface("ElementInternals", x => false);
  class DOMPointReadOnly {
    constructor(x = 0, y = 0, z = 0, w = 1) { this.x = x; this.y = y; this.z = z; this.w = w; }
    static fromPoint(p = {}) { return new DOMPointReadOnly(p.x, p.y, p.z, p.w); }
    toJSON() { return { x: this.x, y: this.y, z: this.z, w: this.w }; }
  }
  def("DOMPointReadOnly", DOMPointReadOnly); def("DOMPoint", class DOMPoint extends DOMPointReadOnly {});

  // Properties scripts read without checking (device detection, feature tests): present, with plausible values.
  const tryDef = (o, k, v) => { try { if (o && !(k in o)) Object.defineProperty(o, k, { value: v, configurable: true, writable: true, enumerable: false }); } catch (e) {} };
  const tryGet = (o, k, get) => { try { if (o && !(k in o)) Object.defineProperty(o, k, { get, set(v) {}, configurable: true, enumerable: false }); } catch (e) {} };
  const noop = () => {};
  tryDef(navigator, "product", "Gecko"); tryDef(navigator, "deviceMemory", 8);
  tryGet(document, "domain", () => location.hostname);
  tryGet(document, "scrollingElement", () => document.documentElement);
  tryDef(document, "fullscreenElement", null); tryDef(document, "pictureInPictureElement", null); tryDef(document, "fullscreenEnabled", false);
  tryGet(document, "styleSheets", () => { const a = []; a.item = i => a[i] || null; return a; });
  tryDef(document, "fonts", { ready: Promise.resolve(), status: "loaded", size: 0, check: () => true, load: () => Promise.resolve([]), add() { return this; },
    delete: () => false, clear: noop, has: () => false, forEach: noop, addEventListener: noop, removeEventListener: noop, [Symbol.iterator]: function* () {} });
  tryDef(document, "implementation", { hasFeature: () => true,
    createHTMLDocument(t) { return typeof DOMParser === "function" ? new DOMParser().parseFromString("<!doctype html><html><head><title>" + (t || "") + "</title></head><body></body></html>", "text/html") : document; } });
  tryDef(globalThis.screen, "orientation", { type: "landscape-primary", angle: 0, onchange: null, addEventListener: noop, removeEventListener: noop,
    dispatchEvent: () => true, lock: () => Promise.reject(typeof DOMException === "function" ? new DOMException("screen.orientation.lock() is not available", "NotSupportedError") : new Error("screen.orientation.lock() is not available")), unlock: noop });
  tryDef(globalThis, "visualViewport", { get width() { return innerWidth; }, get height() { return innerHeight; }, scale: 1, offsetLeft: 0, offsetTop: 0, pageLeft: 0, pageTop: 0,
    onresize: null, onscroll: null, addEventListener: noop, removeEventListener: noop, dispatchEvent: () => true });
  tryDef(globalThis, "opener", null); tryDef(globalThis, "crossOriginIsolated", false);
  tryDef(globalThis, "onerror", null); tryDef(globalThis, "onunhandledrejection", null);
  if (typeof performance === "object") {
    const t0 = Date.now();
    tryDef(performance, "timing", { navigationStart: t0, fetchStart: t0, domainLookupStart: t0, domainLookupEnd: t0, connectStart: t0, connectEnd: t0, requestStart: t0, responseStart: t0,
      responseEnd: t0, domLoading: t0, domInteractive: t0, domContentLoadedEventStart: t0, domContentLoadedEventEnd: t0, domComplete: t0, loadEventStart: t0, loadEventEnd: t0 });
    tryDef(performance, "navigation", { type: 0, redirectCount: 0 });
    tryDef(performance, "memory", { jsHeapSizeLimit: 2147483648, totalJSHeapSize: 10000000, usedJSHeapSize: 10000000 });
  }
  if (typeof Intl === "object") {
    tryDef(Intl, "supportedValuesOf", key => []);
    tryDef(Intl, "Locale", class Locale {
      constructor(tag, opts = {}) { const parts = String(tag).split("-"); this.baseName = String(tag); this.language = parts[0];
        this.region = parts.slice(1).find(p => /^[A-Z]{2}$/.test(p)); this.script = parts.slice(1).find(p => /^[A-Z][a-z]{3}$/.test(p)); Object.assign(this, opts); }
      toString() { return this.baseName; } maximize() { return this; } minimize() { return this; }
    });
    tryDef(Intl, "DisplayNames", class DisplayNames { constructor(l, o = {}) { this.type = o.type; } of(code) { return String(code); } resolvedOptions() { return { locale: "en-US", type: this.type }; } });
    tryDef(Intl, "Segmenter", class Segmenter {
      constructor(l, o = {}) { this.granularity = o.granularity || "grapheme"; }
      segment(str) {
        str = String(str); const out = [];
        if (this.granularity === "word") { const re = /[A-Za-z0-9_']+|[^A-Za-z0-9_']/g; let m; while ((m = re.exec(str))) out.push({ segment: m[0], index: m.index, input: str, isWordLike: /[A-Za-z0-9]/.test(m[0]) }); }
        else if (this.granularity === "sentence") { const re = /[^.!?]+[.!?]*\s*/g; let m; while ((m = re.exec(str))) out.push({ segment: m[0], index: m.index, input: str }); }
        else { let i = 0; for (const ch of str) { out.push({ segment: ch, index: i, input: str }); i += ch.length; } }
        return { [Symbol.iterator]() { return out[Symbol.iterator](); }, containing(n) { return out.find(x => n >= x.index && n < x.index + x.segment.length); } };
      }
      resolvedOptions() { return { locale: "en-US", granularity: this.granularity }; }
    });
  }
  if (typeof MouseEvent === "function" && typeof PointerEvent === "undefined") {
    const pointer = { pointerId: 0, width: 1, height: 1, pressure: 0, tangentialPressure: 0, tiltX: 0, tiltY: 0, twist: 0, pointerType: "", isPrimary: false };
    def("PointerEvent", class PointerEvent extends MouseEvent {
      constructor(type, init = {}) { super(type, init); for (const k in pointer) this[k] = k in init ? init[k] : pointer[k]; }
      getCoalescedEvents() { return []; } getPredictedEvents() { return []; }
    });
  }
  if (typeof Event === "function" && typeof ToggleEvent === "undefined") {
    def("ToggleEvent", class ToggleEvent extends Event {
      constructor(type, init = {}) { super(type, init); this.oldState = init.oldState || ""; this.newState = init.newState || ""; }
    });
  }
})();
""")
_JS_POLYFILL_RES["stubs"] = _jsre.compile(_JS_POLYFILLS["stubs"][0])
_JS_POLYFILL_DEPENDS.update({"EventTarget": ("DOMException",), "Blob": ("TextEncoder", "URL", "EventTarget"),
                             "navigator": ("DOMException",), "Image": ("DOMException",), "fetch": ("URL", "TextEncoder", "DOMException")})



# ============================================================================== ES modules
_MODULE_ENGINE = [None]


class _ModuleVars(dict):
    """The variables of a module: its own bindings, plus live views of everything it imported."""
    __slots__ = ("mod",)

    def __init__(self, mod):
        super().__init__()
        self.mod = mod

    def get(self, name, default=None):
        v = dict.get(self, name, MISSING)
        if v is not MISSING:
            return v
        imp = self.mod.imports.get(name)
        if imp is not None:
            return self.mod.read_import(imp)
        return default

    def __contains__(self, name):
        return dict.__contains__(self, name) or name in self.mod.imports

    def __getitem__(self, name):
        v = self.get(name, MISSING)
        if v is MISSING:
            raise KeyError(name)
        return v


class JSModuleNamespace(JSObject):
    """`import * as ns`: a live, read-only view of a module's exports."""

    def __init__(self, mod):
        super().__init__(None, "Module")
        self.mod = mod

    def get_own_prop(self, key):
        if key.__class__ is str and key in self.mod.export_names():
            return self.mod.read_export(key)
        if key is SYM_TO_STRING_TAG:
            return "Module"
        return MISSING

    def set_own(self, key, value):
        throw_error("TypeError", f"Cannot assign to read only property '{to_string(key) if key.__class__ is str else 'symbol'}' of object '[object Module]'")

    def delete_own(self, key):
        return not (key.__class__ is str and key in self.mod.export_names())

    def own_keys(self, strings=True, symbols=False, enumerable_only=True):
        return sorted(self.mod.export_names()) if strings else []

    def flags(self, key):
        return 0


class JSModule:
    def __init__(self, engine, key):
        self.engine, self.key, self.url = engine, key, key
        self.prog = self.env = None
        self.requests, self.dep_by_request, self.dep_list = [], {}, []
        self.imports, self.import_sources = {}, {}
        self.local_exports, self.indirect, self.stars = {}, {}, []
        self.linked = False
        self.status = "new"
        self.error = None
        self.promise = None
        self.json_loaded, self.json_value = False, UNDEF
        self._ns = self._meta = self._names = None

    # -- exports ---------------------------------------------------------------------------------------------
    def resolve_export(self, name, seen=None):
        seen = set() if seen is None else seen
        mark = (id(self), name)
        if mark in seen:
            return None
        seen.add(mark)
        if name in self.local_exports:
            return ("local", self, self.local_exports[name])
        if name in self.indirect:
            dep, imported = self.indirect[name]
            return ("ns", dep) if imported == "*" else dep.resolve_export(imported, seen)
        if name == "default":
            return None
        for dep in self.stars:
            found = dep.resolve_export(name, seen)
            if found is not None:
                return found
        return None

    def export_names(self, seen=None):
        if self._names is not None:
            return self._names
        seen = set() if seen is None else seen
        if id(self) in seen:
            return set()
        seen.add(id(self))
        names = set(self.local_exports) | set(self.indirect)
        for dep in self.stars:
            names |= {n for n in dep.export_names(seen) if n != "default"}
        if self.linked:
            self._names = names
        return names

    def read_export(self, name):
        found = self.resolve_export(name)
        if found is None:
            return UNDEF
        if found[0] == "ns":
            return found[1].namespace()
        _, mod, local = found
        v = mod.env.vars.get(local, MISSING)
        if v is MISSING or v is TDZ:
            throw_error("ReferenceError", f"Cannot access '{local}' before initialization")
        return v

    def read_import(self, imp):
        dep, imported = imp
        return dep.namespace() if imported == "*" else dep.read_export(imported)

    def namespace(self):
        if self._ns is None:
            self._ns = JSModuleNamespace(self)
        return self._ns

    def import_meta(self):
        if self._meta is None:
            meta = JSObject(_R.ObjectProto)
            meta.put("url", self.url)
            mod = self

            def resolve(this, args):
                return mod.engine.resolve_module(to_string(_arg(args, 0)), mod.url)
            meta.define("resolve", JSNative("resolve", resolve, 1), F_HIDDEN)
            self._meta = meta
        return self._meta

    # -- linking -----------------------------------------------------------------------------------------------
    def link(self):
        if self.linked:
            return
        self.linked = True
        env = self.env
        if self.json_loaded:
            self.local_exports = {"default": "*default*"}
            dict.__setitem__(env.vars, "*default*", self.json_value)
            return
        info = self.prog.module
        self.dep_list = [self.dep_by_request[r] for r in self.requests]
        for source, specs in info["imports"]:
            dep = self.dep_by_request[source]
            for imported, local in specs:
                self.imports[local] = (dep, imported)
                self.import_sources[local] = source
                env.consts.add(local)
        self.local_exports = dict(info["exports_local"])
        for exported, source, imported in info["exports_from"]:
            self.indirect[exported] = (self.dep_by_request[source], imported)
        for source, as_name in info["stars"]:
            dep = self.dep_by_request[source]
            if as_name:
                self.indirect[as_name] = (dep, "*")
            else:
                self.stars.append(dep)
        prog = self.prog                      # declarations exist before any body runs, which cyclic imports rely on
        for name in prog.vars:
            dict.__setitem__(env.vars, name, UNDEF)
        for name, kind in prog.lex:
            dict.__setitem__(env.vars, name, TDZ)
            if kind == "const":
                env.consts.add(name)
        for f in prog.funcs:
            dict.__setitem__(env.vars, f.name, _EV.make_function(f, env))

    def check_imports(self):
        for local, (dep, imported) in self.imports.items():
            if imported != "*" and dep.resolve_export(imported) is None:
                throw_error("SyntaxError", f"The requested module '{self.import_sources[local]}' does not provide an export named '{imported}'")
        for exported, (dep, imported) in self.indirect.items():
            if imported != "*" and dep.resolve_export(imported) is None:
                throw_error("SyntaxError", f"The requested module does not provide an export named '{imported}'")


class _ModuleSupport:
    """Mixed into JSEngine: loading, linking and running ES modules, and dynamic import()."""
    import_map = None
    document_url = ""
    module_source = None            # callable(specifier, referrer, key) -> (text, final address, error message); set by the page

    def _modules(self):
        table = self.__dict__.get("_module_table")
        if table is None:
            table = self.__dict__["_module_table"] = {}
        return table

    def resolve_module(self, spec, referrer):
        referrer = referrer or self.document_url or ""
        imap = self.import_map or {}

        def lookup(table):
            if not table:
                return None
            if spec in table:
                return table[spec]
            best = None
            for k in table:
                if k.endswith("/") and spec.startswith(k) and (best is None or len(k) > len(best)):
                    best = k
            return table[best] + spec[len(best):] if best else None
        mapped = None
        for prefix, table in (imap.get("scopes") or {}).items():
            if referrer.startswith(_jsurlparse.urljoin(self.document_url or "", prefix)):
                mapped = lookup(table)
                if mapped:
                    break
        if mapped is None:
            mapped = lookup(imap.get("imports"))
        if mapped is not None:
            key = _jsurlparse.urljoin(self.document_url or "", mapped)
            self.__dict__.setdefault("_mapped_raw", {})[key] = mapped        # remembered so a root-relative target can be searched for
            return key
        if spec.startswith(("./", "../", "/")) or _jsre.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", spec):
            return _jsurlparse.urljoin(referrer, spec)
        throw_error("TypeError", "Failed to resolve module specifier '" + spec + """'. Relative references must start with either "/", "./", or "../".""")

    def _default_module_source(self, spec, referrer, key):
        u = _jsurlparse.urlsplit(key)
        try:
            if u.scheme in ("http", "https"):
                with _jsurlreq.urlopen(key, timeout=10) as resp:
                    return resp.read().decode("utf-8", "replace"), key, None
            if u.scheme == "file":
                with open(_jsurlreq.url2pathname(_jsurlparse.unquote(u.path)), "r", encoding="utf-8-sig") as fh:
                    return fh.read(), key, None
            if u.scheme == "data":
                _, _, payload = key.partition(",")
                return _jsurlparse.unquote(payload), key, None
        except OSError as exc:
            return None, None, f"Failed to load module script: {key} ({exc})"
        return None, None, f"Failed to resolve module: {key}"

    def _module_new(self, key, text, url):
        mod = JSModule(self, key)
        mod.url = url
        if url.split("?")[0].split("#")[0].lower().endswith(".json"):
            mod.json_loaded = True
            mod.json_value = js_call(self.scope.gobj.get("JSON").get("parse"), UNDEF, [text])
            mod.requests = []
        else:
            try:
                mod.prog = js_parse(text, module=True)
            except JSSyntaxError as e:
                throw_error("SyntaxError", e.message)
            mod.requests = list(mod.prog.module["requests"])
        mod.env = JSScope(self.scope)
        mod.env.vars = _ModuleVars(mod)
        mod.env.has_this, mod.env.this, mod.env.consts = True, UNDEF, set()
        return mod

    def _module_get(self, spec, referrer):
        key = self.resolve_module(spec, referrer)
        table = self._modules()
        if key in table:
            return table[key]
        loader = self.module_source or self._default_module_source
        text, final, error = loader(spec, referrer, key)
        if text is None:
            throw_error("TypeError", error or f"Failed to fetch module: {key}")
        final = final or key
        mod = self._module_new(key, text, final)
        table[key] = mod
        table.setdefault(final, mod)
        try:
            for request in mod.requests:
                mod.dep_by_request[request] = self._module_get(request, mod.url)
        except BaseException:
            table.pop(key, None)
            table.pop(final, None)
            raise
        return mod

    def _module_link_all(self, root):
        order, seen = [], set()

        def visit(m):
            if id(m) in seen:
                return
            seen.add(id(m))
            m.link()
            order.append(m)
            for dep in m.dep_list:
                visit(dep)
        visit(root)
        for m in order:
            m.check_imports()

    def _module_body(self, mod):
        """Run a module's statements. Returns a promise if the module uses top-level await, else None."""
        if mod.prog is None:
            return None

        def body():
            for st in mod.prog.body:
                _EV.exec(st, mod.env)
            return UNDEF
        if mod.prog.module["has_tla"]:
            return js_async_start(body)
        body()
        return None

    def _module_evaluate(self, mod):
        """Evaluate a module after its dependencies. Returns a pending promise, or None when finished."""
        if mod.status == "evaluated":
            if mod.error is not None:
                raise JSThrow(mod.error)
            return mod.promise if mod.promise is not None and mod.promise.state == "pending" else None
        if mod.status == "evaluating":
            return None                                          # a cycle: its importers see what is initialised so far
        mod.status = "evaluating"
        pending = []
        try:
            for dep in mod.dep_list:
                p = self._module_evaluate(dep)
                if p is not None and p.state == "pending":
                    pending.append(p)
        except JSThrow as e:
            mod.status, mod.error = "evaluated", e.value
            raise

        def finish(p2):
            mod.status = "evaluated"
            if p2 is not None:
                js_then_native(p2, lambda v: None, lambda r: setattr(mod, "error", r))
            return p2
        if not pending:
            try:
                return finish(self._module_body(mod))
            except JSThrow as e:
                mod.status, mod.error = "evaluated", e.value
                raise
        mod.promise = JSPromise()
        resolve, reject = _p_resolvers(mod.promise)
        left = [len(pending)]

        def fail(r):
            mod.status, mod.error = "evaluated", r
            reject(r)

        def run():
            try:
                p2 = self._module_body(mod)
            except JSThrow as e:
                fail(e.value)
                return
            if p2 is None:
                mod.status = "evaluated"
                resolve(UNDEF)
            else:
                js_then_native(p2, lambda v: (setattr(mod, "status", "evaluated"), resolve(UNDEF)), fail)

        def one(_):
            left[0] -= 1
            if left[0] == 0:
                run()
        for p in pending:
            js_then_native(p, one, fail)
        return mod.promise

    def _module_run(self, mod, raise_errors=False):
        try:
            self._module_link_all(mod)
            p = self._module_evaluate(mod)
        except JSThrow as e:
            self._uncaught(e.value, raise_errors)
            return None
        except RecursionError:
            self._uncaught(make_error("RangeError", "Maximum call stack size exceeded"), raise_errors)
            return None
        if p is not None:
            js_then_native(p, lambda v: None, lambda r: self._uncaught(r))
        _LOOP.run_microtasks()
        return mod

    def import_module(self, spec, referrer=None, raise_errors=False):
        """Load, link and run a module (and what it imports), like <script type="module" src=...>."""
        try:
            mod = self._module_get(spec, referrer)
        except JSThrow as e:
            self._uncaught(e.value, raise_errors)
            return None
        return self._module_run(mod, raise_errors)

    def run_module_source(self, code, url, raise_errors=False):
        """An inline <script type="module">."""
        try:
            mod = self._module_new(url, code, url)
            self._modules()[url] = mod
            for request in mod.requests:
                mod.dep_by_request[request] = self._module_get(request, url)
        except JSThrow as e:
            self._uncaught(e.value, raise_errors)
            return None
        return self._module_run(mod, raise_errors)

    def dynamic_import(self, spec, referrer):
        p = JSPromise()
        resolve, reject = _p_resolvers(p)
        try:
            mod = self._module_get(spec, referrer)
            self._module_link_all(mod)
            pending = self._module_evaluate(mod)
        except JSThrow as e:
            reject(e.value)
            return p
        if pending is not None:
            js_then_native(pending, lambda v: resolve(mod.namespace()), reject)
        else:
            resolve(mod.namespace())
        return p


def _module_of_scope(scope):
    s = scope
    while s is not None:
        if type(s.vars) is _ModuleVars:
            return s.vars.mod
        s = s.parent
    return None


class JSEngine(_ModuleSupport):
    """One JavaScript global environment.

        engine = JSEngine()
        engine.run("console.log([1, 2, 3].map(x => x * 2))")      # prints  [ 2, 4, 6 ]
        engine.run_until_idle()                                    # fire timers / promise jobs

    The built-in library is shared by all engines in the process; each engine has its own global object.
    """

    def __init__(self, console_sink=None):
        _init_realm()
        _MODULE_ENGINE[0] = self
        if _jssys.getrecursionlimit() < 30000:
            _jssys.setrecursionlimit(30000)
        R = _R
        self.global_obj = JSObject(R.ObjectProto, "global")
        for name, value in R.globals.items():
            self.global_obj.define(name, value, F_HIDDEN)
        for alias in ("globalThis", "global", "self"):
            self.global_obj.define(alias, self.global_obj, F_HIDDEN)
        self.scope = JSScope(None)
        self.scope.gobj = self.global_obj
        self.scope.has_this = True
        self.scope.this = self.global_obj
        R.global_obj = self.global_obj
        R.global_scope = self.scope
        if console_sink is not None:
            _JS_CONSOLE_SINK[0] = console_sink
        _JS_CONSOLE_STATE["indent"] = ""
        _LOOP.on_error = self._loop_error
        self.global_obj.define("eval", JSNative("eval", self._eval, 1), F_HIDDEN)
        self.on_uncaught = None
        self._polyfilled = set()

    # -- polyfills ---------------------------------------------------------------------------------
    def ensure_polyfills(self, source):
        """Install URL / TextEncoder / Intl ... into this engine the first time some code mentions them."""
        for name, rx in list(_JS_POLYFILL_RES.items()):
            if name not in self._polyfilled and rx.search(source):
                for dep in _JS_POLYFILL_DEPENDS.get(name, ()):
                    self.ensure_polyfills(dep)
                self._polyfilled.add(name)
                try:
                    _EV.run_program(js_parse(_JS_POLYFILLS[name][1]), self.scope)
                except (JSSyntaxError, JSThrow) as exc:
                    self._polyfilled.discard(name)
                    _JS_CONSOLE_SINK[0]("error", f"polyfill {name} failed: {exc}")

    # -- running code ------------------------------------------------------------------------------
    def _eval(self, this, args):
        src = _arg(args, 0)
        if type(src) is not str:
            return src
        self.ensure_polyfills(src)
        try:
            prog = js_parse(src)
        except JSSyntaxError as e:
            throw_error("SyntaxError", e.message)
        return _EV.run_program(prog, self.scope)

    def run(self, source, raise_errors=False):
        """Run a script in the global scope. Uncaught errors are reported through console.error
        (or raised as JSThrow when raise_errors is true)."""
        self.ensure_polyfills(source)
        try:
            prog = js_parse(source)
        except JSSyntaxError as e:
            where = f" [{getattr(self, 'script_name', '') or 'script'}: {e.where}]" if e.where else ""
            return self._uncaught(make_error("SyntaxError", e.message + where), raise_errors)
        try:
            value = _EV.run_program(prog, self.scope)
        except JSThrow as e:
            return self._uncaught(e.value, raise_errors)
        except RecursionError:
            return self._uncaught(make_error("RangeError", "Maximum call stack size exceeded"), raise_errors)
        except (_JSBreak, _JSContinue, _JSReturn):
            return self._uncaught(make_error("SyntaxError", "Illegal break, continue or return statement"), raise_errors)
        _LOOP.run_microtasks()
        return value

    def call(self, fn, this=UNDEF, args=(), raise_errors=False):
        """Call a JS function from Python, then run the promise jobs it queued."""
        try:
            result = js_call(fn, this, list(args))
        except JSThrow as e:
            return self._uncaught(e.value, raise_errors)
        except RecursionError:
            return self._uncaught(make_error("RangeError", "Maximum call stack size exceeded"), raise_errors)
        _LOOP.run_microtasks()
        return result

    def _uncaught(self, value, raise_errors=False):
        if raise_errors:
            raise JSThrow(value)
        self._report("Uncaught", value)
        return UNDEF

    def _loop_error(self, kind, value):
        self._report("Uncaught (in promise)" if kind == "unhandledrejection" else "Uncaught", value)

    def _report(self, prefix, value):
        if isinstance(value, JSObject) and value.cls == "Error":
            stack = value.get("stack")
            text = stack.split("\n    at ")[0] if isinstance(stack, str) else js_inspect(value)
            text = to_string(value.get("name")) + (": " + to_string(value.get("message")) if to_string(value.get("message")) else "")
        else:
            text = js_inspect(value)
        message = f"{prefix} {text}"
        if self.on_uncaught is not None:
            self.on_uncaught(message, value)
        js_console_write("error", message)

    # -- event loop -----------------------------------------------------------------------------------------
    def run_until_idle(self, max_ms=10000.0):
        """Run timers and promise jobs to completion, fast-forwarding virtual time."""
        _LOOP.run_until_idle(max_ms)

    def tick(self):
        """Run what is due right now (real time). Returns True if anything ran."""
        return _LOOP.tick()

    def has_pending(self):
        return bool(_LOOP.micro) or _LOOP.has_pending()

    # -- helpers ----------------------------------------------------------------------------------------------
    def inspect(self, value):
        return js_inspect(value)

    def get_global(self, name):
        return self.global_obj.get(name)

    def set_global(self, name, value):
        self.global_obj.define(name, value, F_HIDDEN)


# ===================================================================================== the DOM
# Wires the engine to a page built from the terminal renderer's Element / Text tree (helper.py):
#
#     dom = attach_dom(document, host=helper, base_dir="path/of/the/page")
#     dom.start()                      # runs every <script>, then DOMContentLoaded and load
#     ...
#     dom.pump()                       # in the UI loop: run due timers; True means "redraw the page"
#
# From the UI side, report what the user does and JavaScript sees it as a browser event:
#     dom.click(el)                    # activates a button / checkbox / radio / label / link
#     dom.user_input(el)               # after editing a field: fires `input` then `change`
#     dom.submit(form, submitter)      # fires `submit`; True if no handler called preventDefault()
#     dom.fire(el, "keydown", key="Enter")    # any other event
# and look at dom.console (log lines), dom.dirty (the page changed), or set the on_* hooks below.
#
# Supported: document / window / location / history / navigator / localStorage / sessionStorage,
# Element + Text + DocumentFragment (attributes, classList, style, dataset, innerHTML, querySelector(All),
# closest, matches, insertAdjacentHTML, cloneNode ...), form controls (value, checked, selectedIndex,
# options, validity, submit / reset / FormData), the event system (capture / target / bubble phases,
# once, stopPropagation, preventDefault, onclick="..." attributes and el.onclick = fn, CustomEvent,
# KeyboardEvent, MouseEvent ...), getComputedStyle, <script src> loading and scripts added at run time.
# Collections (children, querySelectorAll ...) are plain arrays, not live lists. MutationObserver,
# IntersectionObserver and ResizeObserver exist as do-nothing stubs. No layout: offsetWidth, scrollTop and
# friends are 0 and getBoundingClientRect() is all zeros. Selectors are whatever the renderer's CSS
# engine understands (no sibling combinators, no :hover).
import os as _jsos
import pathlib as _jspathlib
import shutil as _jsshutil
import urllib.request as _jsurlreq
import urllib.error as _jsurlerr


class _DocTarget:
    """Stands for `document`; the root <html> element hangs below it."""
    __slots__ = ()


class _WinTarget:
    """Stands for `window`."""
    __slots__ = ()


_DOC, _WIN = _DocTarget(), _WinTarget()

_JS_SCRIPT_TYPES = {"", "text/javascript", "application/javascript", "text/ecmascript",
                    "application/ecmascript", "text/jscript", "text/livescript", "application/x-javascript"}
_JS_NO_BUBBLE = {"focus", "blur", "mouseenter", "mouseleave", "load", "unload", "error", "invalid", "scroll",
                 "abort", "pointerenter", "pointerleave"}
_JS_CANCELABLE = {"click", "dblclick", "mousedown", "mouseup", "keydown", "keypress", "keyup", "submit", "reset",
                  "contextmenu", "wheel", "invalid", "beforeinput", "touchstart", "touchmove", "dragstart", "drop"}
_JS_MOUSE = {"click", "dblclick", "mousedown", "mouseup", "mousemove", "mouseover", "mouseout", "mouseenter",
             "mouseleave", "contextmenu", "auxclick"}
_JS_KEY = {"keydown", "keyup", "keypress"}
_JS_FOCUS = {"focus", "blur", "focusin", "focusout"}
_JS_KNOWN_EVENTS = set(_JS_MOUSE) | set(_JS_KEY) | set(_JS_FOCUS) | {
    "input", "change", "submit", "reset", "invalid", "load", "error", "scroll", "resize", "select", "wheel",
    "dragstart", "dragend", "dragover", "drop", "touchstart", "touchend", "touchmove", "hashchange", "popstate",
    "animationend", "transitionend", "copy", "cut", "paste", "toggle", "beforeinput", "pointerdown", "pointerup"}
_JS_BODY_WINDOW_EVENTS = {"load", "unload", "beforeunload", "resize", "hashchange", "popstate", "error",
                          "pageshow", "pagehide", "offline", "online", "storage", "message"}
_JS_EVENT_DEFAULTS = {
    "Event": {},
    "CustomEvent": {"detail": None},
    "UIEvent": {"detail": 0.0},
    "MouseEvent": {"detail": 0.0, "button": 0.0, "buttons": 0.0, "clientX": 0.0, "clientY": 0.0, "screenX": 0.0,
                   "screenY": 0.0, "pageX": 0.0, "pageY": 0.0, "offsetX": 0.0, "offsetY": 0.0, "ctrlKey": False,
                   "shiftKey": False, "altKey": False, "metaKey": False, "relatedTarget": None},
    "KeyboardEvent": {"key": "", "code": "", "keyCode": 0.0, "which": 0.0, "charCode": 0.0, "repeat": False,
                      "location": 0.0, "isComposing": False, "ctrlKey": False, "shiftKey": False, "altKey": False,
                      "metaKey": False},
    "FocusEvent": {"relatedTarget": None},
    "InputEvent": {"data": None, "inputType": "", "isComposing": False},
    "SubmitEvent": {"submitter": None},
}
_JS_EVENT_PARENT = {"MouseEvent": "UIEvent", "KeyboardEvent": "UIEvent", "FocusEvent": "UIEvent",
                    "InputEvent": "UIEvent"}
_JS_HTML_NAMES = {
    "input": "HTMLInputElement", "button": "HTMLButtonElement", "select": "HTMLSelectElement",
    "textarea": "HTMLTextAreaElement", "form": "HTMLFormElement", "label": "HTMLLabelElement",
    "option": "HTMLOptionElement", "img": "HTMLImageElement", "a": "HTMLAnchorElement",
    "div": "HTMLDivElement", "span": "HTMLSpanElement", "p": "HTMLParagraphElement",
    "ul": "HTMLUListElement", "ol": "HTMLOListElement", "li": "HTMLLIElement", "table": "HTMLTableElement",
    "tr": "HTMLTableRowElement", "td": "HTMLTableCellElement", "th": "HTMLTableCellElement",
    "script": "HTMLScriptElement", "style": "HTMLStyleElement", "fieldset": "HTMLFieldSetElement",
    "legend": "HTMLLegendElement", "body": "HTMLBodyElement", "head": "HTMLHeadElement",
    "html": "HTMLHtmlElement", "title": "HTMLTitleElement", "br": "HTMLBRElement", "hr": "HTMLHRElement",
    "pre": "HTMLPreElement", "h1": "HTMLHeadingElement", "h2": "HTMLHeadingElement", "h3": "HTMLHeadingElement",
    "h4": "HTMLHeadingElement", "h5": "HTMLHeadingElement", "h6": "HTMLHeadingElement",
}
_JS_CSS_PROPS = {
    "align-content", "align-items", "align-self", "animation", "background", "background-color",
    "background-image", "border", "border-bottom", "border-color", "border-left", "border-radius",
    "border-right", "border-style", "border-top", "border-width", "bottom", "box-shadow", "box-sizing",
    "clear", "color", "cursor", "display", "flex", "flex-basis", "flex-direction", "flex-flow", "flex-grow",
    "flex-shrink", "flex-wrap", "float", "font", "font-family", "font-size", "font-style", "font-weight",
    "gap", "grid", "height", "justify-content", "justify-items", "left", "letter-spacing", "line-height",
    "list-style", "margin", "margin-bottom", "margin-left", "margin-right", "margin-top", "max-height",
    "max-width", "min-height", "min-width", "opacity", "order", "outline", "overflow", "overflow-x",
    "overflow-y", "padding", "padding-bottom", "padding-left", "padding-right", "padding-top",
    "pointer-events", "position", "right", "text-align", "text-decoration", "text-indent", "text-overflow",
    "text-transform", "top", "transform", "transition", "user-select", "vertical-align", "visibility",
    "white-space", "width", "word-break", "word-wrap", "z-index",
}


def _js_kebab(name):
    if name == "cssFloat":
        return "float"
    return _jsre.sub(r"[A-Z]", lambda m: "-" + m.group(0).lower(), name)


def _js_camel(name):
    return _jsre.sub(r"-([a-z])", lambda m: m.group(1).upper(), name)


def _js_from_py(v):
    if isinstance(v, bool) or v is None or isinstance(v, (str, float, JSObject)):
        return v
    if isinstance(v, int):
        return float(v)
    return v


class JSEvent(JSObject):
    """An Event object. `type`, `target` ... live in props (non-enumerable); the flags are Python attributes."""

    def __init__(self, proto, etype, bubbles=False, cancelable=False, extra=None):
        JSObject.__init__(self, proto, "Event")
        self.etype = etype
        self.bubbles, self.cancelable = bool(bubbles), bool(cancelable)
        self.prevented = self.stopped = self.stopped_now = self.dispatching = False
        base = {"type": etype, "bubbles": self.bubbles, "cancelable": self.cancelable, "target": None,
                "currentTarget": None, "srcElement": None, "eventPhase": 0.0, "composed": False,
                "timeStamp": _LOOP.mono() - _PERF_ORIGIN}
        if extra:
            base.update(extra)
        for k, v in base.items():
            self.define(k, v, F_NONENUM)
        self.define("isTrusted", False)


class _MemStorage:
    """In-memory stand-in for Web Storage (same interface as helper's localStorage)."""

    def __init__(self):
        self._data = {}

    def getItem(self, key):
        return self._data.get(str(key))

    def setItem(self, key, value):
        self._data[str(key)] = str(value)

    def removeItem(self, key):
        self._data.pop(str(key), None)

    def clear(self):
        self._data.clear()

    def key(self, index):
        try:
            return list(self._data)[index]
        except (IndexError, TypeError):
            return None

    def keys(self):
        return self._data.keys()

    def __len__(self):
        return len(self._data)


# ------------------------------------------------------------------------------ bridges
def _js_dom_error(text):
    """Throw a DOMException-style error: name = the part before the first colon."""
    name, _, msg = text.partition(": ")
    err = make_error("Error", msg)
    err.define("name", name, F_HIDDEN)
    err.define("stack", f"{name}: {msg}\n    at <anonymous>", F_HIDDEN)
    raise JSThrow(err)


def _js_guard(method, target, args):
    """Call a Python DOM method; a bug or an unsupported case becomes a JS Error instead of crashing the host."""
    try:
        return method(target, args)
    except (JSThrow, _JSBreak, _JSContinue, _JSReturn, _JSGenReturn, RecursionError):
        raise
    except Exception as e:
        throw_error("Error", f"{type(e).__name__}: {e}")


class _BaseBridge:
    """Routes property access on a JSHost to Python. Subclasses define g_<name> (getter), s_<name> (setter)
    and m_<name> (method); a getter returns MISSING / a setter returns False when the name does not apply,
    which makes it behave as an ordinary JavaScript property."""

    def __init__(self, dom):
        self.dom = dom

    def get(self, host, key):
        if key.__class__ is not str:
            return MISSING
        cache = host.mcache
        if key in cache:
            return cache[key]
        g = getattr(self, "g_" + key, None)
        if g is not None:
            return g(host.target, host)
        m = getattr(self, "m_" + key, None)
        if m is not None:
            target = host.target
            fn = JSNative(key, lambda this, args, m=m, t=target: _js_guard(m, t, args), 0)
            cache[key] = fn
            return fn
        if key[2:] in _JS_KNOWN_EVENTS and key.startswith("on") and self.dom.takes_handlers(host.target):
            fn = self.dom.on_props.get((id(host.target), key[2:]))
            return fn if is_callable(fn) else None           # el.onclick: the handler, or null
        return MISSING

    def put(self, host, key, value):
        if key.__class__ is not str:
            return False
        s = getattr(self, "s_" + key, None)
        if s is not None:
            if s(host.target, value) is not False:
                self.dom.mark()
                return True
            return False
        if key.startswith("on") and (is_callable(value) or value is None) and self.dom.takes_handlers(host.target):
            self.dom.set_on_handler(host.target, key[2:], value)
            return True
        if getattr(self, "g_" + key, None) is not None or getattr(self, "m_" + key, None) is not None:
            return True                                              # read-only: ignore, like sloppy mode
        return False

    def delete(self, host, key):
        return False

    def keys(self, host):
        return [k for k in host.props if k.__class__ is str]

    def inspect(self, host):
        return None


class _NodeBridge(_BaseBridge):
    """What Elements, Text nodes and the Document have in common."""

    # -- tree ---------------------------------------------------------------------------------
    def g_parentNode(self, t, host):
        return self.dom.wrap(self.dom.parent_of(t))

    def g_parentElement(self, t, host):
        p = self.dom.parent_of(t)
        return self.dom.wrap(p if isinstance(p, self.dom.host.Element) else None)

    def g_childNodes(self, t, host):
        return JSArray([self.dom.wrap(c) for c in self.dom.kids(t)])

    def g_firstChild(self, t, host):
        k = self.dom.kids(t)
        return self.dom.wrap(k[0]) if k else None

    def g_lastChild(self, t, host):
        k = self.dom.kids(t)
        return self.dom.wrap(k[-1]) if k else None

    def g_nextSibling(self, t, host):
        return self.dom.wrap(self.dom.sibling(t, 1))

    def g_previousSibling(self, t, host):
        return self.dom.wrap(self.dom.sibling(t, -1))

    def g_isConnected(self, t, host):
        return t is _DOC or self.dom.connected(t)

    def g_ownerDocument(self, t, host):
        return None if t is _DOC else self.dom.doc_host

    def g_textContent(self, t, host):
        return t.text_content() if isinstance(t, self.dom.host.Element) else (None if t is _DOC else t.text)

    def s_textContent(self, t, value):
        self.dom.set_text(t, "" if value is None else to_string(value))

    def m_hasChildNodes(self, t, args):
        return bool(self.dom.kids(t))

    def m_appendChild(self, t, args):
        node = self.dom.unwrap_node(_arg(args, 0))
        self.dom.insert(t, node, None)
        return self.dom.wrap(node)

    def m_insertBefore(self, t, args):
        node = self.dom.unwrap_node(_arg(args, 0))
        ref = _arg(args, 1)
        ref = None if ref is None or ref is UNDEF else self.dom.unwrap_node(ref)
        if ref is not None and ref.parent is not t:
            _js_dom_error("NotFoundError: The node before which the new node is to be inserted is not a child of this node.")
        self.dom.insert(t, node, ref)
        return self.dom.wrap(node)

    def m_removeChild(self, t, args):
        node = self.dom.unwrap_node(_arg(args, 0))
        if node.parent is not t:
            _js_dom_error("NotFoundError: The node to be removed is not a child of this node.")
        self.dom.remove(node)
        return self.dom.wrap(node)

    def m_replaceChild(self, t, args):
        new, old = self.dom.unwrap_node(_arg(args, 0)), self.dom.unwrap_node(_arg(args, 1))
        if old.parent is not t:
            _js_dom_error("NotFoundError: The node to be replaced is not a child of this node.")
        if new is not old:
            self.dom.insert(t, new, old)
            self.dom.remove(old)
        return self.dom.wrap(old)

    def m_contains(self, t, args):
        other = _arg(args, 0)
        if other is None or other is UNDEF:
            return False
        node = self.dom.unwrap_node(other)
        while node is not None:
            if node is t:
                return True
            node = self.dom.parent_of(node)
        return False

    def m_cloneNode(self, t, args):
        return self.dom.wrap(self.dom.clone(t, to_boolean(_arg(args, 0))))

    def m_normalize(self, t, args):
        return UNDEF

    # -- events ----------------------------------------------------------------------------------
    def m_addEventListener(self, t, args):
        return self.dom.event_method(t, "addEventListener", args)

    def m_removeEventListener(self, t, args):
        return self.dom.event_method(t, "removeEventListener", args)

    def m_dispatchEvent(self, t, args):
        return self.dom.event_method(t, "dispatchEvent", args)


class _TextBridge(_NodeBridge):
    def g_nodeType(self, t, host):
        return 8.0 if getattr(t, "_js_comment", None) is not None else 3.0

    def g_nodeName(self, t, host):
        return "#comment" if getattr(t, "_js_comment", None) is not None else "#text"

    def g_nodeValue(self, t, host):
        c = getattr(t, "_js_comment", None)
        return t.text if c is None else c

    def s_nodeValue(self, t, value):
        if getattr(t, "_js_comment", None) is not None:
            t._js_comment = to_string(value)             # a comment's text never becomes visible
        else:
            self.dom.set_text(t, to_string(value))

    g_data, s_data = g_nodeValue, s_nodeValue

    def g_wholeText(self, t, host):
        return t.text

    def g_length(self, t, host):
        return float(len(self.g_nodeValue(t, host)))

    def m_remove(self, t, args):
        self.dom.remove(t)
        return UNDEF

    def m_before(self, t, args):
        self.dom.adjacent(t, "before", args)
        return UNDEF

    def m_after(self, t, args):
        self.dom.adjacent(t, "after", args)
        return UNDEF

    def m_replaceWith(self, t, args):
        self.dom.adjacent(t, "replace", args)
        return UNDEF

    def inspect(self, host):
        c = getattr(host.target, "_js_comment", None)
        text = host.target.text if c is None else c
        return ("#comment " if c is not None else "#text ") + _js_str_escape(text if len(text) <= 40 else text[:37] + "...")


class _ElementBridge(_NodeBridge):
    def get(self, host, key):
        if key.__class__ is str and isinstance(host.target, self.dom.host.form) and key not in host.mcache \
                and getattr(self, "m_" + key, None) is None:
            for c in self.dom.form_controls(host.target):             # form.username -> the control (wins over
                if key in (c.attributes.get("name"), c.attributes.get("id")):   # attributes like form.name)
                    return self.dom.wrap(c)
        return _NodeBridge.get(self, host, key)

    # -- identity ---------------------------------------------------------------------------------
    def g_nodeType(self, t, host):
        return 1.0

    def g_nodeName(self, t, host):
        return t.tag.upper()

    g_tagName = g_nodeName

    def g_localName(self, t, host):
        return t.tag.lower()

    def g_id(self, t, host):
        return self.dom.attr(t, "id") or ""

    def s_id(self, t, value):
        self.dom.set_attr(t, "id", to_string(value))

    def g_className(self, t, host):
        return self.dom.attr(t, "class") or ""

    def s_className(self, t, value):
        self.dom.set_attr(t, "class", to_string(value))

    def g_classList(self, t, host):
        if "classList" not in host.mcache:
            host.mcache["classList"] = self.dom.make_class_list(t)
        return host.mcache["classList"]

    def g_style(self, t, host):
        if "style" not in host.mcache:
            host.mcache["style"] = JSHost(t, self.dom.style_bridge, _R.ObjectProto)
            host.mcache["style"].mcache = {}
        return host.mcache["style"]

    def s_style(self, t, value):
        self.dom.set_attr(t, "style", to_string(value))

    def g_dataset(self, t, host):
        if "dataset" not in host.mcache:
            host.mcache["dataset"] = JSHost(t, self.dom.dataset_bridge, _R.ObjectProto)
            host.mcache["dataset"].mcache = {}
        return host.mcache["dataset"]

    def g_attributes(self, t, host):
        items = []
        for name in self.dom.attr_names(t):
            items.append(js_obj(name=name, value=self.dom.attr(t, name) or ""))
        arr = JSArray(items)
        for it in items:
            arr.props[it.props["name"]] = it
        return arr

    # -- navigation ---------------------------------------------------------------------------------
    def g_children(self, t, host):
        return JSArray([self.dom.wrap(c) for c in t.children if isinstance(c, self.dom.host.Element)])

    def g_childElementCount(self, t, host):
        return float(sum(1 for c in t.children if isinstance(c, self.dom.host.Element)))

    def g_firstElementChild(self, t, host):
        return self.dom.wrap(next((c for c in t.children if isinstance(c, self.dom.host.Element)), None))

    def g_lastElementChild(self, t, host):
        return self.dom.wrap(next((c for c in reversed(t.children) if isinstance(c, self.dom.host.Element)), None))

    def g_nextElementSibling(self, t, host):
        return self.dom.wrap(self.dom.sibling(t, 1, True))

    def g_previousElementSibling(self, t, host):
        return self.dom.wrap(self.dom.sibling(t, -1, True))

    # -- content --------------------------------------------------------------------------------------
    def g_innerHTML(self, t, host):
        return t.innerHTML

    def s_innerHTML(self, t, value):
        self.dom.set_inner_html(t, "" if value is None else to_string(value))

    def g_outerHTML(self, t, host):
        return t._serialize_child(t)

    def s_outerHTML(self, t, value):
        self.dom.adjacent_html(t, "replace", to_string(value))

    def g_innerText(self, t, host):
        return self.dom.strip_ansi(t.innerText)

    def s_innerText(self, t, value):
        self.dom.set_text(t, "" if value is None else to_string(value))

    # -- form controls --------------------------------------------------------------------------------------
    def g_value(self, t, host):
        h = self.dom.host
        if isinstance(t, h.input_):
            if t.kind in ("checkbox", "radio"):
                return str(t.attributes.get("value") or "on")
            return t.value
        if isinstance(t, (h.textarea, h.select)):
            return t.value
        if isinstance(t, h.option):
            return t.value
        if isinstance(t, h.button):
            return str(t.attributes.get("value") or "")
        return MISSING

    def s_value(self, t, value):
        h = self.dom.host
        v = "" if value is None else to_string(value)
        if isinstance(t, h.input_):
            if t.kind in ("checkbox", "radio"):
                t.attributes["value"] = v
            else:
                t.value = v
            return True
        if isinstance(t, h.textarea):
            t.value = v
            return True
        if isinstance(t, h.select):
            opts = t.options()
            t.index = next((i for i, o in enumerate(opts) if o.value == v), -1)
            return True
        if isinstance(t, (h.option, h.button)):
            self.dom.set_attr(t, "value", v)
            return True
        return False

    def g_defaultValue(self, t, host):
        h = self.dom.host
        if isinstance(t, h.input_):
            return str(t.attributes.get("value") or "")
        if isinstance(t, h.textarea):
            return t.text_content()
        return MISSING

    def g_checked(self, t, host):
        return t.checked if isinstance(t, self.dom.host.input_) else MISSING

    def s_checked(self, t, value):
        if not isinstance(t, self.dom.host.input_):
            return False
        if t.kind == "radio" and to_boolean(value):
            self.dom.check_radio(t)
        else:
            t.checked = to_boolean(value)
        return True

    def g_defaultChecked(self, t, host):
        return t.has_attr("checked") if isinstance(t, self.dom.host.input_) else MISSING

    def g_type(self, t, host):
        h = self.dom.host
        if isinstance(t, (h.input_, h.button)):
            return t.kind
        if isinstance(t, h.textarea):
            return "textarea"
        if isinstance(t, h.select):
            return "select-one"
        return self.dom.attr(t, "type") or ""

    def s_type(self, t, value):
        self.dom.set_attr(t, "type", to_string(value))

    def g_form(self, t, host):
        h = self.dom.host
        if not isinstance(t, (h.input_, h.select, h.textarea, h.button, h.fieldset, h.label, h.option)):
            return MISSING
        return self.dom.wrap(self.dom.form_of(t))

    def g_elements(self, t, host):
        if not isinstance(t, self.dom.host.form):
            return MISSING
        controls = self.dom.form_controls(t)
        arr = JSArray([self.dom.wrap(c) for c in controls])
        for c in controls:
            for key in (c.attributes.get("name"), c.attributes.get("id")):
                if key and key not in arr.props:
                    arr.props[key] = self.dom.wrap(c)
        return arr

    def g_length(self, t, host):
        h = self.dom.host
        if isinstance(t, h.form):
            return float(len(self.dom.form_controls(t)))
        if isinstance(t, h.select):
            return float(len(t.options()))
        return MISSING

    def g_options(self, t, host):
        if not isinstance(t, self.dom.host.select):
            return MISSING
        return JSArray([self.dom.wrap(o) for o in t.options()])

    def g_selectedIndex(self, t, host):
        if not isinstance(t, self.dom.host.select):
            return MISSING
        return float(t.index if 0 <= t.index < len(t.options()) else -1)

    def s_selectedIndex(self, t, value):
        if not isinstance(t, self.dom.host.select):
            return False
        t.index = to_int(value)

    def g_selected(self, t, host):
        h = self.dom.host
        if not isinstance(t, h.option):
            return MISSING
        sel = self.dom.parent_of(t)
        return isinstance(sel, h.select) and sel.selected() is t

    def s_selected(self, t, value):
        h = self.dom.host
        if not isinstance(t, h.option):
            return False
        sel = self.dom.parent_of(t)
        if isinstance(sel, h.select) and to_boolean(value):
            sel.index = sel.options().index(t)

    def g_text(self, t, host):
        h = self.dom.host
        if isinstance(t, h.option):
            return t.caption()
        if isinstance(t, h.script):
            return t.text_content()
        return MISSING

    def g_index(self, t, host):
        h = self.dom.host
        sel = self.dom.parent_of(t)
        if isinstance(t, h.option) and isinstance(sel, h.select):
            return float(sel.options().index(t))
        return MISSING

    def g_valueAsNumber(self, t, host):
        if not isinstance(t, self.dom.host.input_):
            return MISSING
        n = self.dom.host._num(t.value, float)
        return _NAN if n is None else n

    def s_valueAsNumber(self, t, value):
        if not isinstance(t, self.dom.host.input_):
            return False
        n = to_number(value)
        t.value = "" if n != n else _js_num_to_str(n)

    def g_willValidate(self, t, host):
        return self.dom.will_validate(t)

    def g_validationMessage(self, t, host):
        return self.dom.validation_message(t)

    def g_validity(self, t, host):
        msg = self.dom.validation_message(t)
        h = self.dom.host
        required_missing = bool(msg) and t.has_attr("required") and not getattr(t, "value", "") \
            and not (isinstance(t, h.input_) and t.kind in ("checkbox", "radio"))
        return js_obj(valid=not msg, valueMissing=required_missing, customError=bool(getattr(t, "_js_custom_validity", "")),
                      typeMismatch=False, patternMismatch=False, tooLong=False, tooShort=False,
                      rangeUnderflow=False, rangeOverflow=False, stepMismatch=False, badInput=False)

    def g_labels(self, t, host):
        f = self.dom.form_of(t) or self.dom.root
        fid = t.attributes.get("id")
        return JSArray([self.dom.wrap(l) for l in f.walk()
                        if isinstance(l, self.dom.host.label) and fid and l.attributes.get("for") == fid])

    def g_control(self, t, host):
        if not isinstance(t, self.dom.host.label):
            return MISSING
        return self.dom.wrap(self.dom.label_control(t))

    def g_htmlFor(self, t, host):
        return self.dom.attr(t, "for") or ""

    def s_htmlFor(self, t, value):
        self.dom.set_attr(t, "for", to_string(value))

    def g_tabIndex(self, t, host):
        n = self.dom.host._num(t.attributes.get("tabindex"), int)
        return float(0 if n is None else n)

    def s_tabIndex(self, t, value):
        self.dom.set_attr(t, "tabindex", to_string(value))

    def g_maxLength(self, t, host):
        n = self.dom.host._num(t.attributes.get("maxlength"), int)
        return float(-1 if n is None else n)

    def g_minLength(self, t, host):
        n = self.dom.host._num(t.attributes.get("minlength"), int)
        return float(-1 if n is None else n)

    # -- layout (there is none) ----------------------------------------------------------------------------------
    def g_offsetParent(self, t, host):
        return None

    def g_isContentEditable(self, t, host):
        return False

    def g_ownerSVGElement(self, t, host):
        return None

    def m_getBoundingClientRect(self, t, args):
        return js_obj(x=0.0, y=0.0, top=0.0, left=0.0, right=0.0, bottom=0.0, width=0.0, height=0.0)

    def m_getClientRects(self, t, args):
        return JSArray([])

    def m_scrollIntoView(self, t, args):
        return UNDEF

    m_scrollTo = m_scrollBy = m_scroll = m_select = m_setSelectionRange = m_scrollIntoView

    # -- attributes --------------------------------------------------------------------------------------------------
    def m_getAttribute(self, t, args):
        v = self.dom.attr(t, to_string(_arg(args, 0)).lower())
        return None if v is None else v

    def m_setAttribute(self, t, args):
        self.dom.set_attr(t, to_string(_arg(args, 0)).lower(), to_string(_arg(args, 1)))
        return UNDEF

    def m_removeAttribute(self, t, args):
        self.dom.remove_attr(t, to_string(_arg(args, 0)).lower())
        return UNDEF

    def m_hasAttribute(self, t, args):
        return self.dom.attr(t, to_string(_arg(args, 0)).lower()) is not None

    def m_hasAttributes(self, t, args):
        return bool(self.dom.attr_names(t))

    def m_getAttributeNames(self, t, args):
        return JSArray(self.dom.attr_names(t))

    def m_toggleAttribute(self, t, args):
        name = to_string(_arg(args, 0)).lower()
        force = _arg(args, 1)
        has = self.dom.attr(t, name) is not None
        want = (not has) if force is UNDEF else to_boolean(force)
        if want and not has:
            self.dom.set_attr(t, name, "")
        elif has and not want:
            self.dom.remove_attr(t, name)
        return want

    # -- queries -----------------------------------------------------------------------------------------------------------
    def m_querySelector(self, t, args):
        r = self.dom.query(t, to_string(_arg(args, 0)), first=True)
        return self.dom.wrap(r[0]) if r else None

    def m_querySelectorAll(self, t, args):
        return JSArray([self.dom.wrap(e) for e in self.dom.query(t, to_string(_arg(args, 0)))])

    def m_matches(self, t, args):
        return self.dom.matches(t, to_string(_arg(args, 0)))

    m_webkitMatchesSelector = m_matches

    def m_closest(self, t, args):
        sel = to_string(_arg(args, 0))
        node = t
        while isinstance(node, self.dom.host.Element):
            if self.dom.matches(node, sel):
                return self.dom.wrap(node)
            node = node.parent
        return None

    def m_getElementsByTagName(self, t, args):
        return JSArray([self.dom.wrap(e) for e in self.dom.by_tag(t, to_string(_arg(args, 0)))])

    def m_getElementsByClassName(self, t, args):
        return JSArray([self.dom.wrap(e) for e in self.dom.by_class(t, to_string(_arg(args, 0)))])

    # -- mutation --------------------------------------------------------------------------------------------------------------
    def m_remove(self, t, args):
        h = self.dom.host
        if isinstance(t, h.select) and args:                      # select.remove(index)
            opts = t.options()
            i = to_int(args[0])
            if 0 <= i < len(opts):
                self.dom.remove(opts[i])
            return UNDEF
        self.dom.remove(t)
        return UNDEF

    def m_add(self, t, args):                                     # select.add(option, before?)
        node = self.dom.unwrap_node(_arg(args, 0))
        ref = _arg(args, 1)
        if type(ref) in _NUM_TYPES:
            opts = t.options()
            ref = opts[int(ref)] if 0 <= int(ref) < len(opts) else None
        else:
            ref = None if ref is None or ref is UNDEF else self.dom.unwrap_node(ref)
        self.dom.insert(t, node, ref)
        return UNDEF

    def m_append(self, t, args):
        for a in args:
            self.dom.insert(t, self.dom.to_node(a), None)
        return UNDEF

    def m_prepend(self, t, args):
        first = t.children[0] if t.children else None
        for a in args:
            self.dom.insert(t, self.dom.to_node(a), first)
        return UNDEF

    def m_replaceChildren(self, t, args):
        self.dom.set_children(t, [self.dom.to_node(a) for a in args])
        return UNDEF

    def m_before(self, t, args):
        self.dom.adjacent(t, "before", args)
        return UNDEF

    def m_after(self, t, args):
        self.dom.adjacent(t, "after", args)
        return UNDEF

    def m_replaceWith(self, t, args):
        self.dom.adjacent(t, "replace", args)
        return UNDEF

    def m_insertAdjacentHTML(self, t, args):
        self.dom.adjacent_html(t, to_string(_arg(args, 0)).lower(), to_string(_arg(args, 1)))
        return UNDEF

    def m_insertAdjacentText(self, t, args):
        self.dom.adjacent_nodes(t, to_string(_arg(args, 0)).lower(), [self.dom.host.Text(to_string(_arg(args, 1)))])
        return UNDEF

    def m_insertAdjacentElement(self, t, args):
        node = self.dom.unwrap_node(_arg(args, 1))
        self.dom.adjacent_nodes(t, to_string(_arg(args, 0)).lower(), [node])
        return self.dom.wrap(node)

    # -- behaviour ---------------------------------------------------------------------------------------------------------------------
    def m_click(self, t, args):
        self.dom.click(t)
        return UNDEF

    def m_focus(self, t, args):
        self.dom.focus(t)
        return UNDEF

    def m_blur(self, t, args):
        self.dom.blur(t)
        return UNDEF

    def m_submit(self, t, args):                                  # form.submit(): no event, no validation
        if isinstance(t, self.dom.host.form):
            self.dom.submit(t, None, validate=False, fire_event=False)
        return UNDEF

    def m_requestSubmit(self, t, args):
        if isinstance(t, self.dom.host.form):
            sub = _arg(args, 0)
            self.dom.submit(t, None if sub is UNDEF or sub is None else self.dom.unwrap_node(sub))
        return UNDEF

    def m_reset(self, t, args):
        if isinstance(t, self.dom.host.form):
            self.dom.reset_form(t)
        return UNDEF

    def m_checkValidity(self, t, args):
        return self.dom.check_validity(t, report=False)

    def m_reportValidity(self, t, args):
        return self.dom.check_validity(t, report=True)

    def m_setCustomValidity(self, t, args):
        t._js_custom_validity = to_string(_arg(args, 0))
        return UNDEF

    def m_animate(self, t, args):
        return js_obj()

    def inspect(self, host):
        t = host.target
        attrs = t._format_attrs()
        if len(attrs) > 60:
            attrs = attrs[:57] + "..."
        return f"<{t.tag}{attrs}>" + ("…</" + t.tag + ">" if t.children else "")


def _js_reflect(cls, prop, attr, boolean=False, number=False):
    """Install g_/s_ for a property that mirrors an HTML attribute."""
    if boolean:
        def getter(self, t, host):
            return t.has_attr(attr)

        def setter(self, t, value):
            if to_boolean(value):
                self.dom.set_attr(t, attr, "")
            else:
                self.dom.remove_attr(t, attr)
    else:
        def getter(self, t, host):
            return self.dom.attr(t, attr) or ""

        def setter(self, t, value):
            self.dom.set_attr(t, attr, to_string(value))
    setattr(cls, "g_" + prop, getter)
    setattr(cls, "s_" + prop, setter)


for _p, _a in (("name", "name"), ("placeholder", "placeholder"), ("src", "src"), ("href", "href"),
               ("alt", "alt"), ("title", "title"), ("lang", "lang"), ("action", "action"), ("method", "method"),
               ("target", "target"), ("rel", "rel"), ("min", "min"), ("max", "max"), ("step", "step"),
               ("pattern", "pattern"), ("accept", "accept"), ("autocomplete", "autocomplete"), ("role", "role"),
               ("dir", "dir"), ("enctype", "enctype")):
    _js_reflect(_ElementBridge, _p, _a)
for _p, _a in (("disabled", "disabled"), ("required", "required"), ("readOnly", "readonly"),
               ("hidden", "hidden"), ("multiple", "multiple"), ("autofocus", "autofocus"),
               ("noValidate", "novalidate"), ("async", "async"), ("defer", "defer")):
    _js_reflect(_ElementBridge, _p, _a, boolean=True)
for _p in ("offsetWidth", "offsetHeight", "offsetTop", "offsetLeft", "clientWidth", "clientHeight", "clientTop",
           "clientLeft", "scrollWidth", "scrollHeight", "scrollTop", "scrollLeft"):
    setattr(_ElementBridge, "g_" + _p, lambda self, t, host: 0.0)
    setattr(_ElementBridge, "s_" + _p, lambda self, t, value: True)

_URL_TAGS = ("a", "area", "link", "img", "script", "source", "iframe", "video", "audio", "embed", "track")


def _el_resolved_url(self, t):
    raw = self.dom.attr(t, "href" if t.tag in ("a", "area", "link") else "src") or ""
    if not raw or raw.startswith(("javascript:", "data:", "#")) and t.tag != "a":
        return raw
    return _jsurlparse.urljoin(self.dom.base or self.dom.url, raw)


def _g_href(self, t, host):
    return _el_resolved_url(self, t) if t.tag in _URL_TAGS else (self.dom.attr(t, "href") or "")


def _g_src(self, t, host):
    return _el_resolved_url(self, t) if t.tag in _URL_TAGS else (self.dom.attr(t, "src") or "")


def _url_part(name):
    def getter(self, t, host):
        if t.tag not in ("a", "area"):
            return MISSING
        u = _jsurlparse.urlsplit(_el_resolved_url(self, t))
        if name == "protocol":
            return (u.scheme + ":") if u.scheme else ":"
        if name == "host":
            return u.netloc.rpartition("@")[2]
        if name == "hostname":
            return u.hostname or ""
        if name == "port":
            return str(u.port) if u.port else ""
        if name == "pathname":
            return u.path or ("/" if u.netloc else "")
        if name == "search":
            return "?" + u.query if u.query else ""
        if name == "hash":
            return "#" + u.fragment if u.fragment else ""
        if name == "origin":
            return f"{u.scheme}://{u.netloc.rpartition('@')[2]}" if u.scheme in ("http", "https") else "null"
    return getter


def _s_href(self, t, value):
    self.dom.set_attr(t, "href" if t.tag in ("a", "area", "link") else "src", to_string(value))


_ElementBridge.g_href, _ElementBridge.g_src = _g_href, _g_src
for _part in ("protocol", "host", "hostname", "port", "pathname", "search", "hash", "origin"):
    setattr(_ElementBridge, "g_" + _part, _url_part(_part))


def _g_selectedOptions(self, t, host):
    if not isinstance(t, self.dom.host.select):
        return MISSING
    opts = t.options()
    return JSArray([self.dom.wrap(opts[t.index])] if 0 <= t.index < len(opts) else [])


def _g_content(self, t, host):
    """<template>.content: a fragment holding a parsed copy of the template's markup."""
    if t.tag != "template":
        return MISSING
    frag = self.dom.host.div()
    frag.tag = "#document-fragment"
    frag._js_fragment = True
    for n in self.dom.parse_fragment(t.innerHTML):
        frag.append(n)
    return self.dom.wrap(frag)


_ElementBridge.g_selectedOptions, _ElementBridge.g_content = _g_selectedOptions, _g_content



class _DocBridge(_NodeBridge):
    def g_nodeType(self, t, host):
        return 9.0

    def g_nodeName(self, t, host):
        return "#document"

    def g_nodeValue(self, t, host):
        return None

    def g_documentElement(self, t, host):
        return self.dom.wrap(self.dom.root)

    def g_body(self, t, host):
        return self.dom.wrap(self.dom.find_tag("body"))

    def g_head(self, t, host):
        return self.dom.wrap(self.dom.find_tag("head"))

    def g_title(self, t, host):
        el = self.dom.find_tag("title")
        return _jsre.sub(r"\s+", " ", el.text_content()).strip() if el is not None else ""

    def s_title(self, t, value):
        el = self.dom.find_tag("title")
        if el is None:
            el = self.dom.create_element("title")
            head = self.dom.find_tag("head")
            self.dom.insert(head if head is not None else self.dom.root, el, None)
        self.dom.set_text(el, to_string(value))

    def g_forms(self, t, host):
        return JSArray([self.dom.wrap(e) for e in self.dom.root.walk() if isinstance(e, self.dom.host.form)])

    def g_images(self, t, host):
        return JSArray([self.dom.wrap(e) for e in self.dom.root.walk() if isinstance(e, self.dom.host.img)])

    def g_links(self, t, host):
        return JSArray([self.dom.wrap(e) for e in self.dom.root.walk()
                        if isinstance(e, self.dom.host.a) and "href" in e.attributes])

    def g_scripts(self, t, host):
        return JSArray([self.dom.wrap(e) for e in self.dom.root.walk() if isinstance(e, self.dom.host.script)])

    def g_readyState(self, t, host):
        return self.dom.ready_state

    def g_cookie(self, t, host):
        if self.dom.cookie_hook is not None:
            return self.dom.cookie_hook.get(self.dom.url)
        return "; ".join(f"{k}={v}" for k, v in self.dom.cookies.items())

    def s_cookie(self, t, value):
        if self.dom.cookie_hook is not None:
            self.dom.cookie_hook.set(self.dom.url, to_string(value))
            return
        first = to_string(value).split(";")[0]
        if "=" in first:
            k, v = first.split("=", 1)
            self.dom.cookies[k.strip()] = v.strip()

    def g_location(self, t, host):
        return self.dom.location_host

    def s_location(self, t, value):
        self.dom.navigate(to_string(value))

    def g_URL(self, t, host):
        return self.dom.url

    g_documentURI = g_baseURI = g_URL

    def g_referrer(self, t, host):
        return ""

    def g_characterSet(self, t, host):
        return "UTF-8"

    g_charset = g_inputEncoding = g_characterSet

    def g_contentType(self, t, host):
        return "text/html"

    def g_compatMode(self, t, host):
        return "CSS1Compat"

    def g_doctype(self, t, host):
        return None

    def g_defaultView(self, t, host):
        return self.dom.global_obj

    def g_activeElement(self, t, host):
        return self.dom.wrap(self.dom.active or self.dom.find_tag("body"))

    def g_currentScript(self, t, host):
        return self.dom.wrap(self.dom.current_script)

    def g_hidden(self, t, host):
        return False

    def g_visibilityState(self, t, host):
        return "visible"

    def g_childNodes(self, t, host):
        return JSArray([self.dom.wrap(self.dom.root)])

    def g_firstChild(self, t, host):
        return self.dom.wrap(self.dom.root)

    g_lastChild = g_firstChild

    def g_children(self, t, host):
        return JSArray([self.dom.wrap(self.dom.root)])

    def g_firstElementChild(self, t, host):
        return self.dom.wrap(self.dom.root)

    g_lastElementChild = g_firstElementChild

    def g_parentNode(self, t, host):
        return None

    g_parentElement = g_nextSibling = g_previousSibling = g_ownerDocument = g_parentNode

    def m_getElementById(self, t, args):
        return self.dom.wrap(self.dom.root.getElementById(to_string(_arg(args, 0))))

    def m_querySelector(self, t, args):
        r = self.dom.query(self.dom.root, to_string(_arg(args, 0)), first=True, include_self=True)
        return self.dom.wrap(r[0]) if r else None

    def m_querySelectorAll(self, t, args):
        return JSArray([self.dom.wrap(e) for e in
                        self.dom.query(self.dom.root, to_string(_arg(args, 0)), include_self=True)])

    def m_getElementsByTagName(self, t, args):
        return JSArray([self.dom.wrap(e) for e in self.dom.by_tag(self.dom.root, to_string(_arg(args, 0)), True)])

    def m_getElementsByClassName(self, t, args):
        return JSArray([self.dom.wrap(e) for e in self.dom.by_class(self.dom.root, to_string(_arg(args, 0)))])

    def m_getElementsByName(self, t, args):
        name = to_string(_arg(args, 0))
        return JSArray([self.dom.wrap(e) for e in self.dom.root.walk() if e.attributes.get("name") == name])

    def m_createElement(self, t, args):
        tag = to_string(_arg(args, 0))
        if not _jsre.match(r"^[A-Za-z][^\s/>]*$", tag):
            _js_dom_error("InvalidCharacterError: The tag name provided ('" + tag + "') is not a valid name.")
        return self.dom.wrap(self.dom.create_element(tag))

    m_createElementNS = lambda self, t, args: self.m_createElement(t, args[1:])

    def m_createTextNode(self, t, args):
        return self.dom.wrap(self.dom.host.Text(to_string(_arg(args, 0))))

    def m_createComment(self, t, args):
        node = self.dom.host.Text("")                    # shows nothing; the comment's own text is kept aside
        node._js_comment = to_string(_arg(args, 0)) if args else ""
        return self.dom.wrap(node)

    def m_createDocumentFragment(self, t, args):
        frag = self.dom.host.div()
        frag.tag = "#document-fragment"
        frag._js_fragment = True
        return self.dom.wrap(frag)

    def m_createEvent(self, t, args):
        kind = to_string(_arg(args, 0)).replace("Events", "Event").replace("HTMLEvent", "Event")
        kind = kind if kind in self.dom.event_protos else "Event"
        return JSEvent(self.dom.event_protos[kind], "", False, False, dict(_JS_EVENT_DEFAULTS.get(kind, {})))

    def m_write(self, t, args):
        body = self.dom.find_tag("body") or self.dom.root
        self.dom.adjacent_html(body, "beforeend", "".join(to_string(a) for a in args))
        return UNDEF

    def m_writeln(self, t, args):
        return self.m_write(t, list(args) + ["\n"])

    def m_hasFocus(self, t, args):
        return True

    def m_open(self, t, args):
        return self.dom.doc_host

    m_close = lambda self, t, args: UNDEF
    m_execCommand = lambda self, t, args: False
    m_elementFromPoint = lambda self, t, args: None
    m_getSelection = lambda self, t, args: None

    def inspect(self, host):
        return "#document"


class _StyleBridge(_BaseBridge):
    """el.style and getComputedStyle(el)."""

    def __init__(self, dom, computed=False):
        _BaseBridge.__init__(self, dom)
        self.computed = computed

    def decl(self, el, create=False):
        st = el.attributes.get("style")
        if not isinstance(st, dict):
            st = self.dom.host._parse_inline_style(st) if isinstance(st, str) else {}
            if create or st:
                el.attributes["style"] = st
        return st

    def values(self, el):
        if self.computed:
            return el.styles
        return self.decl(el)

    def css_name(self, key):
        name = key if "-" in key else _js_kebab(key)
        return name

    def known(self, el, name):
        return name in _JS_CSS_PROPS or name in self.values(el) or name.startswith("--")

    def get(self, host, key):
        if key.__class__ is not str:
            return MISSING
        el = host.target
        cache = host.mcache
        if key in cache:
            return cache[key]
        if key == "cssText":
            return "; ".join(f"{k}: {v}" for k, v in self.values(el).items()) if not self.computed else ""
        if key == "length":
            return float(len(self.values(el)))
        method = {"getPropertyValue": self._get_prop, "setProperty": self._set_prop,
                  "removeProperty": self._remove_prop, "item": self._item}.get(key)
        if method is not None:
            cache[key] = JSNative(key, lambda this, args, m=method, el=el: m(el, args), 1)
            return cache[key]
        if key.isdigit():
            vals = list(self.values(el))
            i = int(key)
            return vals[i] if i < len(vals) else MISSING
        name = self.css_name(key)
        if not self.known(el, name):
            return MISSING
        v = self.values(el).get(name)
        if v is None and self.computed:
            v = self.computed_default(el, name)
        return "" if v is None else str(v)

    def computed_default(self, el, name):
        if name == "display":
            h = self.dom.host
            return "block" if isinstance(el, h.BlockElement) else "inline"
        if name == "visibility":
            return "visible"
        return None

    def put(self, host, key, value):
        if key.__class__ is not str:
            return False
        if self.computed:
            return True                                    # getComputedStyle() results are read-only
        el = host.target
        if key == "cssText":
            el.attributes["style"] = self.dom.host._parse_inline_style(to_string(value))
            self.dom.restyle(el)
            return True
        name = self.css_name(key)
        if not (name in _JS_CSS_PROPS or "-" in key or name.startswith("--") or name in self.decl(el)):
            return False
        self._write(el, name, "" if value is None else to_string(value))
        return True

    def _write(self, el, name, value):
        value = _jsre.sub(r"\s*!important\s*$", "", value.strip(), flags=_jsre.I)
        st = self.decl(el, create=True)
        if value == "":
            st.pop(name, None)
        else:
            st[name] = value
        self.dom.restyle(el)

    def _get_prop(self, el, args):
        v = self.values(el).get(to_string(_arg(args, 0)).lower())
        return "" if v is None else str(v)

    def _set_prop(self, el, args):
        if not self.computed:
            self._write(el, to_string(_arg(args, 0)).lower(), to_string(_arg(args, 1)))
        return UNDEF

    def _remove_prop(self, el, args):
        old = self._get_prop(el, args)
        if not self.computed:
            self._write(el, to_string(_arg(args, 0)).lower(), "")
        return old

    def _item(self, el, args):
        vals = list(self.values(el))
        i = to_int(_arg(args, 0))
        return vals[i] if 0 <= i < len(vals) else ""

    def delete(self, host, key):
        if key.__class__ is str and not self.computed:
            name = self.css_name(key)
            if name in self.decl(host.target):
                self._write(host.target, name, "")
                return True
        return False

    def keys(self, host):
        return [_js_camel(k) for k in self.values(host.target)]

    def inspect(self, host):
        return "CSSStyleDeclaration {" + ", ".join(f"{_js_camel(k)}: '{v}'" for k, v in self.values(host.target).items()) + "}"


class _DatasetBridge(_BaseBridge):
    def get(self, host, key):
        if key.__class__ is not str:
            return MISSING
        v = host.target.attributes.get("data-" + _js_kebab(key))
        return MISSING if v is None or v is False else ("" if v is True else str(v))

    def put(self, host, key, value):
        if key.__class__ is not str:
            return False
        self.dom.set_attr(host.target, "data-" + _js_kebab(key), to_string(value))
        return True

    def delete(self, host, key):
        if key.__class__ is str and ("data-" + _js_kebab(key)) in host.target.attributes:
            self.dom.remove_attr(host.target, "data-" + _js_kebab(key))
            return True
        return False

    def keys(self, host):
        return [_js_camel(k[5:]) for k in host.target.attributes if k.startswith("data-")]


class _StorageBridge(_BaseBridge):
    """localStorage / sessionStorage over any Python object with getItem / setItem / removeItem / clear / key."""

    def __init__(self, dom, store):
        _BaseBridge.__init__(self, dom)
        self.store = store

    def _count(self):
        try:
            return len(self.store)
        except TypeError:
            return int(getattr(self.store, "length", 0))

    def get(self, host, key):
        if key.__class__ is not str:
            return MISSING
        s = self.store
        if key in host.mcache:
            return host.mcache[key]
        natives = {
            "getItem": lambda this, args: s.getItem(to_string(_arg(args, 0))),
            "setItem": lambda this, args: (s.setItem(to_string(_arg(args, 0)), to_string(_arg(args, 1))), UNDEF)[1],
            "removeItem": lambda this, args: (s.removeItem(to_string(_arg(args, 0))), UNDEF)[1],
            "clear": lambda this, args: (s.clear(), UNDEF)[1],
            "key": lambda this, args: s.key(to_int(_arg(args, 0))),
        }
        if key in natives:
            host.mcache[key] = JSNative(key, natives[key], 1)
            return host.mcache[key]
        if key == "length":
            return float(self._count())
        v = s.getItem(key)
        return MISSING if v is None else v

    def put(self, host, key, value):
        if key.__class__ is not str or key in ("length", "getItem", "setItem", "removeItem", "clear", "key"):
            return key.__class__ is str
        self.store.setItem(key, to_string(value))
        return True

    def delete(self, host, key):
        if key.__class__ is str and self.store.getItem(key) is not None:
            self.store.removeItem(key)
            return True
        return False

    def keys(self, host):
        return list(self.store.keys())

    def inspect(self, host):
        return "Storage {" + ", ".join(f"{k}: {_js_str_escape(str(self.store.getItem(k)))}" for k in self.store.keys()) + "}"


class _LocationBridge(_BaseBridge):
    PARTS = ("href", "protocol", "host", "hostname", "port", "pathname", "search", "hash", "origin")

    def get(self, host, key):
        if key.__class__ is not str:
            return MISSING
        dom = self.dom
        u = _jsurlparse.urlsplit(dom.url)
        if key == "href":
            return dom.url
        if key == "protocol":
            return u.scheme + ":"
        if key == "host":
            return u.netloc
        if key == "hostname":
            return u.hostname or ""
        if key == "port":
            return str(u.port or "")
        if key == "pathname":
            return u.path or "/"
        if key == "search":
            return "?" + u.query if u.query else ""
        if key == "hash":
            return "#" + u.fragment if u.fragment else ""
        if key == "origin":
            return f"{u.scheme}://{u.netloc}" if u.netloc else "null"
        if key in ("assign", "replace"):
            host.mcache[key] = JSNative(key, lambda this, args: (dom.navigate(to_string(_arg(args, 0))), UNDEF)[1], 1)
            return host.mcache[key]
        if key == "reload":
            host.mcache[key] = JSNative(key, lambda this, args: (dom.navigate(dom.url, reload=True), UNDEF)[1], 0)
            return host.mcache[key]
        if key == "toString":
            host.mcache[key] = JSNative(key, lambda this, args: dom.url, 0)
            return host.mcache[key]
        return MISSING

    def put(self, host, key, value):
        if key.__class__ is not str or key not in self.PARTS or key == "origin":
            return False
        v = to_string(value)
        u = _jsurlparse.urlsplit(self.dom.url)
        if key == "href":
            new = v
        elif key == "hash":
            new = _jsurlparse.urlunsplit(u._replace(fragment=v.lstrip("#")))
        elif key == "search":
            new = _jsurlparse.urlunsplit(u._replace(query=v.lstrip("?")))
        elif key == "pathname":
            new = _jsurlparse.urlunsplit(u._replace(path=v))
        elif key == "protocol":
            new = _jsurlparse.urlunsplit(u._replace(scheme=v.rstrip(":")))
        else:
            new = _jsurlparse.urlunsplit(u._replace(netloc=v))
        self.dom.navigate(new)
        return True

    def keys(self, host):
        return list(self.PARTS)

    def inspect(self, host):
        return f"Location {{ href: {_js_str_escape(self.dom.url)} }}"


# ------------------------------------------------------------------------------------------ the page
def _env_number(name, default):
    try:
        return float(_jsos.environ.get(name, default))
    except ValueError:
        return float(default)


SCRIPT_BUDGET = _env_number("TUIBROWSER_JS_BUDGET", 8)           # seconds a page's scripts get while it loads
TICK_BUDGET = _env_number("TUIBROWSER_JS_TICK", 2)               # ... and per timer / event round afterwards
MAX_SCRIPT_CHARS = int(_env_number("TUIBROWSER_JS_MAX_SCRIPT", 1_500_000))


class JSDom:
    """The JavaScript view of one page. See the section header for how to drive it."""

    def __init__(self, document, host=None, engine=None, base_dir=None, url=None, storage=None, session_storage=None,
                 cookies=None, http=None, base=None):
        if host is None:
            import helper as host
        self.cookie_hook = cookies              # object with get(url) -> 'a=1; b=2' and set(url, 'a=1; Path=/') (the browser's cookie jar)
        self.http_hook = http                   # callable(url, method, body, headers) -> (status, text, final_url, headers)
        self.base = base                        # <base href>, when the page has one
        self.host = host
        self.root = document
        self.base_dir = base_dir or getattr(host, "IMAGE_BASE_DIR", None) or _jsos.getcwd()
        self.url = url or (_jspathlib.Path(self.base_dir).resolve().as_uri() + "/index.html")
        self.console = []                                   # [(level, text)] from console.log & friends
        self.on_console = None                              # f(level, text)
        self.on_change = None                               # f() after the page changed (see pump())
        self.on_submit = None                               # f(form, submitter) for a submit nobody cancelled
        self.on_alert = None                                # f(message)
        self.on_confirm = None                              # f(message) -> bool
        self.on_prompt = None                               # f(message, default) -> str or None
        self.on_navigate = None                             # f(url) for a link / location change to another page
        self.on_invalid = None                              # f(element, message) when validation blocks a submit
        self.dirty = False
        self.ready_state = "loading"
        self.cookies = {}
        self.active = None
        self.current_script = None
        self.wrappers, self.listeners, self.on_props, self.inline_cache = {}, {}, {}, {}
        self.depth = 0
        self.engine = engine or JSEngine(console_sink=self._console_sink)
        self.engine.document_url = url or ""
        self.engine.module_source = self._module_source
        self._deferred_modules, self._collecting_modules, self._inline_modules = [], False, 0
        if engine is not None:
            _JS_CONSOLE_SINK[0] = self._console_sink
        self.engine.on_uncaught = None
        self.global_obj = self.engine.global_obj
        self.local_storage = storage if storage is not None else self._default_storage()
        self.session_storage = session_storage if session_storage is not None else _MemStorage()
        self._install_ua_styles()
        self._init_protos()
        self.style_bridge = _StyleBridge(self)
        self.computed_bridge = _StyleBridge(self, computed=True)
        self.dataset_bridge = _DatasetBridge(self)
        self.b_el, self.b_text, self.b_doc = _ElementBridge(self), _TextBridge(self), _DocBridge(self)
        self.doc_host = self._host(_DOC, self.b_doc, self.document_proto)
        self.location_host = JSHost(_DOC, _LocationBridge(self), _R.ObjectProto)
        self.location_host.mcache = {}
        self._install_globals()

    # -- setup -----------------------------------------------------------------------------------------
    def _console_sink(self, level, text):
        self.console.append((level, text))
        if self.on_console is not None:
            self.on_console(level, text)

    def _default_storage(self):
        getter = getattr(self.host, "get_local_storage", None)
        if getter is not None:
            try:
                return getter()
            except Exception:
                pass
        return _MemStorage()

    def _install_ua_styles(self):
        styles = getattr(self.host, "STYLES", None)
        if isinstance(styles, dict) and "[hidden]" not in styles:
            styles["[hidden]"] = {"display": "none"}        # the `hidden` attribute, as in a browser
            self.root._compute_styles()

    def _init_protos(self):
        R = _R
        self.node_proto = JSObject(R.ObjectProto)
        self.element_proto = JSObject(self.node_proto)
        self.html_element_proto = JSObject(self.element_proto)
        self.text_proto = JSObject(self.node_proto)
        self.document_proto = JSObject(self.node_proto)
        self.tag_protos = {}
        self.event_protos = {}
        self.event_ctors = {}
        for proto, tag in ((self.node_proto, "Node"), (self.element_proto, "Element"),
                           (self.html_element_proto, "HTMLElement"), (self.text_proto, "Text"),
                           (self.document_proto, "HTMLDocument")):
            proto.define(SYM_TO_STRING_TAG, tag, F_NONENUM | F_READONLY)
        self._init_events()

    def _illegal_ctor(self, name, proto, check):
        def call(this, args):
            throw_error("TypeError", "Illegal constructor")
        ctor = JSNative(name, call, 0, lambda args, nt: call(None, args))
        ctor.define("prototype", proto, F_FROZEN)
        proto.define("constructor", ctor, F_HIDDEN)
        ctor.instance_check = check
        self.global_obj.define(name, ctor, F_HIDDEN)
        return ctor

    def _install_globals(self):
        g, R = self.global_obj, _R
        h = self.host

        def const(name, value):
            g.define(name, value, F_HIDDEN)

        def native(name, fn, length=0):
            g.define(name, JSNative(name, fn, length), F_HIDDEN)

        def accessor(name, fget, fset=None):
            g.define(name, JSAccessor(JSNative("get " + name, lambda this, args: fget()),
                                      JSNative("set " + name, lambda this, args: (fset(_arg(args, 0)), UNDEF)[1]) if fset else None),
                     F_NONENUM)

        native("__http", self._http_request, 4)
        native("__parse_html", self._parse_html, 1)
        const("window", g)
        const("document", self.doc_host)
        accessor("location", lambda: self.location_host, lambda v: self.navigate(to_string(v)))
        for name in ("parent", "top", "frames"):
            const(name, g)
        const("name", "")
        const("closed", False)
        const("origin", "null")
        const("isSecureContext", False)
        const("devicePixelRatio", 1.0)
        for name in ("scrollX", "scrollY", "pageXOffset", "pageYOffset", "screenX", "screenY"):
            const(name, 0.0)
        size = lambda: _jsshutil.get_terminal_size(fallback=(80, 24))
        accessor("innerWidth", lambda: float(size().columns))
        accessor("innerHeight", lambda: float(size().lines))
        accessor("outerWidth", lambda: float(size().columns))
        accessor("outerHeight", lambda: float(size().lines))
        screen = js_obj()
        for k, fn in (("width", lambda: float(size().columns)), ("height", lambda: float(size().lines))):
            screen.define(k, JSAccessor(JSNative(k, lambda this, args, fn=fn: fn())), F_NONENUM)
        screen.props.update(availWidth=float(size().columns), availHeight=float(size().lines), colorDepth=24.0, pixelDepth=24.0)
        const("screen", screen)
        const("navigator", js_obj(userAgent="Mozilla/5.0 (X11; Terminal) JSEngine/1.0", appName="Netscape",
                                  appVersion="5.0", language="en-US", languages=JSArray(["en-US", "en"]),
                                  platform=_jssys.platform, onLine=True, cookieEnabled=True, vendor="",
                                  hardwareConcurrency=1.0, maxTouchPoints=0.0, webdriver=False))
        hist = js_obj(length=1.0, state=None, scrollRestoration="auto")
        for name, fn in (("pushState", self._history_push), ("replaceState", self._history_push),
                         ("back", lambda a: UNDEF), ("forward", lambda a: UNDEF), ("go", lambda a: UNDEF)):
            hist.define(name, JSNative(name, lambda this, args, fn=fn: fn(args), 3), F_HIDDEN)
        const("history", hist)
        for name, store in (("localStorage", self.local_storage), ("sessionStorage", self.session_storage)):
            bridge = _StorageBridge(self, store)
            host = JSHost(store, bridge, R.ObjectProto)
            host.mcache = {}
            const(name, host)

        for name in ("addEventListener", "removeEventListener", "dispatchEvent"):
            native(name, lambda this, args, name=name: self.event_method(_WIN, name, args), 2)
        native("alert", lambda this, args: self._alert(to_string(_arg(args, 0)) if args else ""), 1)
        native("confirm", lambda this, args: self._confirm(to_string(_arg(args, 0)) if args else ""), 1)
        native("prompt", lambda this, args: self._prompt(to_string(_arg(args, 0)) if args else "",
                                                         "" if _arg(args, 1) is UNDEF else to_string(args[1])), 2)
        for name in ("open", "getSelection"):
            native(name, lambda this, args: None, 0)
        for name in ("close", "focus", "blur", "stop", "print", "scrollTo", "scrollBy", "scroll", "postMessage",
                     "moveTo", "resizeTo"):
            native(name, lambda this, args: UNDEF, 0)
        native("getComputedStyle", self._get_computed_style, 1)
        native("matchMedia", self._match_media, 1)

        # constructors for instanceof / Node.ELEMENT_NODE
        node = self._illegal_ctor("Node", self.node_proto, lambda v: isinstance(v, JSHost) and (
            v.target is _DOC or isinstance(v.target, (h.Element, h.Text))))
        for k, v in (("ELEMENT_NODE", 1.0), ("TEXT_NODE", 3.0), ("COMMENT_NODE", 8.0), ("DOCUMENT_NODE", 9.0),
                     ("DOCUMENT_FRAGMENT_NODE", 11.0)):
            node.define(k, v, F_FROZEN)
        is_el = lambda v: isinstance(v, JSHost) and isinstance(v.target, h.Element)
        self._illegal_ctor("Element", self.element_proto, is_el)
        self._illegal_ctor("HTMLElement", self.html_element_proto, is_el)
        self._illegal_ctor("Text", self.text_proto, lambda v: isinstance(v, JSHost) and isinstance(v.target, h.Text))
        self._illegal_ctor("Document", self.document_proto, lambda v: isinstance(v, JSHost) and v.target is _DOC)
        self.global_obj.define("HTMLDocument", g.get("Document"), F_HIDDEN)
        seen = {}
        for tag, cname in _JS_HTML_NAMES.items():
            seen.setdefault(cname, []).append(tag)
        for cname, tags in seen.items():
            proto = JSObject(self.html_element_proto)
            proto.define(SYM_TO_STRING_TAG, cname, F_NONENUM | F_READONLY)
            for tag in tags:
                self.tag_protos[tag] = proto
            self._illegal_ctor(cname, proto, lambda v, tags=tags: isinstance(v, JSHost)
                               and isinstance(v.target, h.Element) and v.target.tag in tags)
        self._init_event_ctors()
        self._init_formdata()
        self._init_observers()

    def _init_observers(self):
        g = self.global_obj
        for name in ("MutationObserver", "IntersectionObserver", "ResizeObserver", "PerformanceObserver"):
            proto = JSObject(_R.ObjectProto)

            def construct(args, nt, proto=proto):
                return JSObject(_proto_from(nt, proto), "Observer")
            ctor = JSNative(name, lambda this, args, name=name: throw_error("TypeError", f"Failed to construct '{name}': Please use the 'new' operator"),
                            1, construct)
            ctor.define("prototype", proto, F_FROZEN)
            proto.define("constructor", ctor, F_HIDDEN)
            for m in ("observe", "unobserve", "disconnect"):
                proto.define(m, JSNative(m, lambda this, args: UNDEF, 1), F_HIDDEN)
            proto.define("takeRecords", JSNative("takeRecords", lambda this, args: JSArray([]), 0), F_HIDDEN)
            g.define(name, ctor, F_HIDDEN)

    # -- JS-visible helpers ---------------------------------------------------------------------------------
    def _alert(self, msg):
        if self.on_alert is not None:
            self.on_alert(msg)
        else:
            self.console.append(("alert", msg))
        return UNDEF

    def _confirm(self, msg):
        return bool(self.on_confirm(msg)) if self.on_confirm is not None else False

    def _prompt(self, msg, default):
        if self.on_prompt is None:
            return None
        r = self.on_prompt(msg, default)
        return None if r is None else str(r)

    def _match_media(self, this, args):
        query = to_string(_arg(args, 0))
        judge = getattr(self.host, "_media_matches", None)
        o = js_obj(matches=bool(judge(query)) if judge else False, media=query, onchange=None)
        for m in ("addListener", "removeListener", "addEventListener", "removeEventListener"):
            o.define(m, JSNative(m, lambda t, a: UNDEF, 1), F_HIDDEN)
        return o

    def _get_computed_style(self, this, args):
        el = _arg(args, 0)
        if not (isinstance(el, JSHost) and isinstance(el.target, self.host.Element)):
            throw_error("TypeError", "Failed to execute 'getComputedStyle' on 'Window': parameter 1 is not of type 'Element'.")
        out = JSHost(el.target, self.computed_bridge, _R.ObjectProto)
        out.mcache = {}
        return out

    def _history_push(self, args):
        url = _arg(args, 2)
        if url is not UNDEF and url is not None:
            self.url = _jsurlparse.urljoin(self.url, to_string(url))
        return UNDEF

    def navigate(self, target, reload=False):
        new = _jsurlparse.urljoin(self.base or self.url, target)
        old = _jsurlparse.urlsplit(self.url)
        nu = _jsurlparse.urlsplit(new)
        if not reload and (old._replace(fragment="") == nu._replace(fragment="")):
            if old.fragment != nu.fragment:
                self.url = new
                self.fire(_WIN, "hashchange", oldURL=_js_from_py(_jsurlparse.urlunsplit(old)), newURL=new)
            return
        if self.on_navigate is not None:
            self.on_navigate(new)
        else:
            self.console.append(("warn", f"navigation to {new} is not supported in this page"))

    # -- events: JS-side constructors ---------------------------------------------------------------------------------
    def _init_events(self):
        base = JSObject(_R.ObjectProto)
        self.event_protos["Event"] = base
        for kind in _JS_EVENT_DEFAULTS:
            if kind != "Event":
                self.event_protos[kind] = JSObject(self.event_protos.get(_JS_EVENT_PARENT.get(kind, "Event"), base))
        P = base

        @_def(P, "preventDefault")
        def _(this, args):
            if isinstance(this, JSEvent) and this.cancelable:
                this.prevented = True
            return UNDEF

        @_def(P, "stopPropagation")
        def _(this, args):
            if isinstance(this, JSEvent):
                this.stopped = True
            return UNDEF

        @_def(P, "stopImmediatePropagation")
        def _(this, args):
            if isinstance(this, JSEvent):
                this.stopped = this.stopped_now = True
            return UNDEF

        @_def(P, "composedPath")
        def _(this, args):
            return JSArray([this.props["target"]] if isinstance(this, JSEvent) and this.props["target"] is not None else [])

        @_def(P, "initEvent")
        def _(this, args):
            if isinstance(this, JSEvent):
                this.etype = to_string(_arg(args, 0))
                this.props["type"] = this.etype
                this.bubbles, this.cancelable = to_boolean(_arg(args, 1)), to_boolean(_arg(args, 2))
                this.props["bubbles"], this.props["cancelable"] = this.bubbles, this.cancelable
            return UNDEF

        _getter(P, "defaultPrevented")(lambda this, args: bool(getattr(this, "prevented", False)))
        _getter(P, "returnValue")(lambda this, args: not getattr(this, "prevented", False))
        _getter(P, "cancelBubble")(lambda this, args: bool(getattr(this, "stopped", False)))
        for k, v in (("NONE", 0.0), ("CAPTURING_PHASE", 1.0), ("AT_TARGET", 2.0), ("BUBBLING_PHASE", 3.0)):
            P.define(k, v, F_FROZEN)

    def _init_event_ctors(self):
        g = self.global_obj
        for kind, proto in self.event_protos.items():
            proto.define(SYM_TO_STRING_TAG, kind, F_NONENUM | F_READONLY)

            def construct(args, nt, kind=kind, proto=proto):
                if not args:
                    throw_error("TypeError", f"Failed to construct '{kind}': 1 argument required, but only 0 present.")
                init = _arg(args, 1)
                extra = dict(self._defaults(kind))
                bubbles = cancelable = False
                if isinstance(init, JSObject):
                    for k in init.own_keys(True, False):
                        v = init.get(k)
                        if k == "bubbles":
                            bubbles = to_boolean(v)
                        elif k == "cancelable":
                            cancelable = to_boolean(v)
                        else:
                            extra[k] = v
                return JSEvent(_proto_from(nt, proto), to_string(args[0]), bubbles, cancelable, extra)

            def call(this, args, kind=kind):
                throw_error("TypeError", f"Failed to construct '{kind}': Please use the 'new' operator, this DOM object constructor cannot be called as a function.")
            ctor = JSNative(kind, call, 1, construct)
            ctor.define("prototype", proto, F_FROZEN)
            proto.define("constructor", ctor, F_HIDDEN)
            ctor.instance_check = lambda v, proto=proto: isinstance(v, JSEvent) and self._proto_has(v, proto)
            g.define(kind, ctor, F_HIDDEN)
            self.event_ctors[kind] = ctor

    @staticmethod
    def _proto_has(obj, proto):
        o = obj.proto
        while o is not None:
            if o is proto:
                return True
            o = o.proto
        return False

    def _defaults(self, kind):
        out = {}
        parent = _JS_EVENT_PARENT.get(kind)
        if parent:
            out.update(_JS_EVENT_DEFAULTS.get(parent, {}))
        out.update(_JS_EVENT_DEFAULTS.get(kind, {}))
        return out

    # -- FormData -------------------------------------------------------------------------------------------------------
    def _init_formdata(self):
        P = JSObject(_R.ObjectProto)
        P.define(SYM_TO_STRING_TAG, "FormData", F_NONENUM | F_READONLY)

        def construct(args, nt):
            fd = JSObject(_proto_from(nt, P), "FormData")
            fd.pairs = []
            src = _arg(args, 0)
            if src is not UNDEF and src is not None:
                if not (isinstance(src, JSHost) and isinstance(src.target, self.host.form)):
                    throw_error("TypeError", "Failed to construct 'FormData': parameter 1 is not of type 'HTMLFormElement'.")
                fd.pairs = self.form_pairs(src.target)
            return fd

        def call(this, args):
            throw_error("TypeError", "Failed to construct 'FormData': Please use the 'new' operator.")
        ctor = JSNative("FormData", call, 0, construct)
        ctor.define("prototype", P, F_FROZEN)
        P.define("constructor", ctor, F_HIDDEN)
        self.global_obj.define("FormData", ctor, F_HIDDEN)

        def pairs(this):
            if not hasattr(this, "pairs"):
                throw_error("TypeError", "Illegal invocation")
            return this.pairs

        @_def(P, "append", 2)
        def _(this, args):
            pairs(this).append([to_string(_arg(args, 0)), to_string(_arg(args, 1))])
            return UNDEF

        @_def(P, "set", 2)
        def _(this, args):
            name, value, ps = to_string(_arg(args, 0)), to_string(_arg(args, 1)), pairs(this)
            for p in ps:
                if p[0] == name:
                    p[1] = value
                    this.pairs = [q for i, q in enumerate(ps) if q[0] != name or q is p]
                    return UNDEF
            ps.append([name, value])
            return UNDEF

        @_def(P, "get", 1)
        def _(this, args):
            name = to_string(_arg(args, 0))
            return next((p[1] for p in pairs(this) if p[0] == name), None)

        @_def(P, "getAll", 1)
        def _(this, args):
            name = to_string(_arg(args, 0))
            return JSArray([p[1] for p in pairs(this) if p[0] == name])

        @_def(P, "has", 1)
        def _(this, args):
            name = to_string(_arg(args, 0))
            return any(p[0] == name for p in pairs(this))

        @_def(P, "delete", 1)
        def _(this, args):
            name = to_string(_arg(args, 0))
            this.pairs = [p for p in pairs(this) if p[0] != name]
            return UNDEF

        @_def(P, "forEach", 1)
        def _(this, args):
            fn = _need_callable(_arg(args, 0))
            for k, v in list(pairs(this)):
                fn.call(_arg(args, 1), [v, k, this])
            return UNDEF

        def it(kind):
            def native(this, args):
                def gen():
                    for k, v in list(pairs(this)):
                        yield k if kind == "keys" else (v if kind == "values" else JSArray([k, v]))
                return js_make_iterator(gen())
            return native
        for kind in ("keys", "values", "entries"):
            P.define(kind, JSNative(kind, it(kind), 0), F_HIDDEN)
        P.define(SYM_ITERATOR, P.props["entries"], F_HIDDEN)

    def form_pairs(self, form_el, submitter=None):
        out = []
        for name, value in form_el.data(submitter).items():
            for v in (value if isinstance(value, list) else [value]):
                out.append([name, str(v)])
        return out

    # -- wrapping Python nodes for JavaScript ------------------------------------------------------------------
    def _host(self, node, bridge, proto):
        h = JSHost(node, bridge, proto)
        h.mcache = {}
        self.wrappers[id(node)] = h
        return h

    def wrap(self, node):
        if node is None:
            return None
        if node is _WIN:
            return self.global_obj
        if node is _DOC:
            return self.doc_host
        h = self.wrappers.get(id(node))
        if h is not None and h.target is node:
            return h
        if isinstance(node, self.host.Text):
            return self._host(node, self.b_text, self.text_proto)
        if isinstance(node, self.host.Element):
            proto = self.tag_protos.get(node.tag) or self.html_element_proto
            if node.tag not in self.host.HTML_TAGS and node.tag not in _JS_HTML_NAMES:
                proto = self._unknown_proto()
            return self._host(node, self.b_el, proto)
        throw_error("TypeError", "Cannot wrap value as a DOM node")

    def _unknown_proto(self):
        p = self.tag_protos.get("#unknown")
        if p is None:
            p = JSObject(self.html_element_proto)
            p.define(SYM_TO_STRING_TAG, "HTMLUnknownElement", F_NONENUM | F_READONLY)
            self.tag_protos["#unknown"] = p
        return p

    def unwrap_node(self, v):
        if isinstance(v, JSHost) and (isinstance(v.target, (self.host.Element, self.host.Text)) or v.target is _DOC):
            return v.target
        throw_error("TypeError", "Failed to execute on 'Node': parameter 1 is not of type 'Node'.")

    def to_node(self, v):
        if isinstance(v, JSHost) and isinstance(v.target, (self.host.Element, self.host.Text)):
            return v.target
        return self.host.Text(to_string(v))

    def takes_handlers(self, target):
        return target is _DOC or isinstance(target, self.host.Element)

    # -- tree helpers ---------------------------------------------------------------------------------------------------
    def parent_of(self, node):
        if node is _DOC:
            return None
        p = node.parent
        if p is None and node is self.root:
            return _DOC
        return p

    def kids(self, node):
        if node is _DOC:
            return [self.root]
        return node.children if isinstance(node, self.host.Element) else []

    def sibling(self, node, step, elements_only=False):
        p = node.parent
        if p is None:
            return None
        kids = p.children
        i = next((n for n, c in enumerate(kids) if c is node), None)
        if i is None:
            return None
        i += step
        while 0 <= i < len(kids):
            if not elements_only or isinstance(kids[i], self.host.Element):
                return kids[i]
            i += step
        return None

    def root_of(self, node):
        while node.parent is not None:
            node = node.parent
        return node

    def connected(self, node):
        return self.root_of(node) is self.root

    def find_tag(self, tag):
        if self.root.tag == tag:
            return self.root
        return next((e for e in self.root.walk() if e.tag == tag), None)

    def iter_subtree(self, node):
        if isinstance(node, self.host.Element):
            yield node
            yield from node.walk()

    def restyle(self, el):
        el._compute_styles()
        self.mark()

    def mark(self):
        self.dirty = True

    def strip_ansi(self, text):
        f = getattr(self.host, "visible", None)
        return f(text) if f else _jsre.sub(r"\x1b\[[0-9;]*[A-Za-z]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)", "", text)

    def create_element(self, tag):
        h = self.host
        t = tag.lower()
        cls = h.HTML_TAGS.get(t) or h.div
        el = cls()
        if t not in h.HTML_TAGS:
            el.tag = t
        return el

    def clone(self, node, deep):
        h = self.host
        if isinstance(node, h.Text):
            return h.Text(node.text)
        attrs = {k: (dict(v) if isinstance(v, dict) else v) for k, v in node.attributes.items()}
        try:
            new = type(node)(**attrs)
        except TypeError:
            new = self.create_element(node.tag)
            new.attributes.update(attrs)
        new.tag = node.tag
        if deep:
            for c in node.children:
                new.add(self.clone(c, True))
        if isinstance(node, h.input_):
            new.value, new.checked = node.value, node.checked
        elif isinstance(node, h.textarea):
            new.value = node.value
        elif isinstance(node, h.select):
            new.index = node.index
        new._compute_styles()
        return new

    # -- tree mutation ---------------------------------------------------------------------------------------------------
    def _detach(self, node):
        p = node.parent
        if p is not None:
            p.children[:] = [c for c in p.children if c is not node]
            node.parent = None
        return p

    def insert(self, parent, node, ref=None, run_scripts=True):
        h = self.host
        if parent is _DOC:
            _js_dom_error("HierarchyRequestError: Only one element on document allowed.")
        if not isinstance(parent, h.Element):
            _js_dom_error("HierarchyRequestError: This node type does not support this method.")
        if getattr(node, "_js_fragment", False):
            moved = list(node.children)
            for c in moved:
                self._detach(c)
            for c in moved:
                self._insert_one(parent, c, ref, run_scripts)
            return
        self._insert_one(parent, node, ref, run_scripts)

    def _insert_one(self, parent, node, ref, run_scripts, restyle=True):
        h = self.host
        a = parent
        while a is not None:                                       # a node can't become its own descendant
            if a is node:
                _js_dom_error("HierarchyRequestError: The new child element contains the parent.")
            a = a.parent
        old = self._detach(node)
        if old is not None and old is not parent:
            old._compute_styles()
        kids = parent.children
        idx = next((i for i, c in enumerate(kids) if c is ref), len(kids)) if ref is not None else len(kids)
        kids.insert(idx, node)
        node.set_parent(parent)
        self._after_change(parent, node, run_scripts, restyle)

    def remove(self, node):
        if node is _DOC:
            return
        p = self._detach(node)
        if p is not None:
            self._after_change(p, None, False)
        if self.active is node:
            self.active = None

    def _after_change(self, parent, node, run_scripts, restyle=True):
        h = self.host
        if restyle:
            parent._compute_styles()
        if isinstance(parent, h.select):
            sel = parent
            opts = sel.options()
            if node is not None and isinstance(node, h.option) and node.has_attr("selected"):
                sel.index = opts.index(node)
            elif not (-1 <= sel.index < len(opts)):
                sel.index = 0 if opts else -1
        elif isinstance(parent, h.textarea):
            parent.reset()
        if node is not None and self.connected(parent):
            styled = False
            for e in self.iter_subtree(node):
                if isinstance(e, h.style):
                    e._parse_css()
                    styled = True
            if styled:
                self.root._compute_styles()
            if run_scripts:
                for e in list(self.iter_subtree(node)):
                    if isinstance(e, h.script) and not getattr(e, "_js_ran", False):
                        self.run_script(e)
        self.mark()

    def set_children(self, el, nodes):
        for c in el.children:
            c.parent = None
        el.children = []
        for n in nodes:
            if getattr(n, "_js_fragment", False):
                for c in list(n.children):
                    self._detach(c)
                    self._insert_one(el, c, None, True, False)
            else:
                self._insert_one(el, n, None, True, False)
        self._after_change(el, None, False)

    def set_text(self, node, text):
        h = self.host
        if isinstance(node, h.Text):
            node.text = text
            self.mark()
            return
        if node is _DOC:
            return
        self.set_children(node, [h.Text(text)] if text else [])
        if isinstance(node, h.textarea):
            node.reset()

    def parse_fragment(self, html, from_inner=True):
        """HTML text -> Text / Element nodes. (Built here rather than with the renderer's own fragment parser,
        which passes style="..." through as a string.)"""
        h = self.host
        parser = h._HTMLTreeParser()
        parser.feed(html)
        parser.close()
        nodes = []
        for child in parser.root.children:
            nodes.extend(self._build(child))
        for n in nodes:
            self._normalize(n, from_inner)
        return nodes

    def _build(self, node):
        h = self.host
        if node.text is not None:
            return [h.Text(node.text)]
        attrs = {}
        for k, v in node.attrs.items():
            attrs["for_" if k == "for" else k] = v if v is not None else True
        if isinstance(attrs.get("style"), str):
            attrs["style"] = h._parse_inline_style(attrs["style"])
        cls = h.HTML_TAGS.get(node.tag) or h.div
        el = cls(**attrs)
        if node.tag not in h.HTML_TAGS:
            el.tag = node.tag
        for c in node.children:
            for py in self._build(c):
                el.add(py)
        return [el]

    def _normalize(self, node, from_inner):
        h = self.host
        if not isinstance(node, h.Element):
            return
        for e in self.iter_subtree(node):
            st = e.attributes.get("style")
            if isinstance(st, str):
                e.attributes["style"] = h._parse_inline_style(st)
            if isinstance(e, h.script):
                e._js_ran = True                                    # scripts set through innerHTML never run
            if isinstance(e, (h.input_, h.select, h.textarea)):
                e.reset()

    def set_inner_html(self, el, html):
        self.set_children(el, self.parse_fragment(html))
        h = self.host
        if isinstance(el, h.select):
            el.reset()
        elif isinstance(el, h.textarea):
            el.reset()

    def adjacent_nodes(self, el, pos, nodes):
        if pos == "afterbegin":
            first = el.children[0] if el.children else None
            for n in nodes:
                self.insert(el, n, first)
        elif pos == "beforeend":
            for n in nodes:
                self.insert(el, n, None)
        elif pos in ("beforebegin", "afterend", "before", "after", "replace"):
            parent = el.parent
            if parent is None:
                if pos in ("before", "after", "replace"):
                    return
                _js_dom_error("NoModificationAllowedError: The element has no parent.")
            ref = el if pos in ("beforebegin", "before") else self.sibling(el, 1)
            for n in nodes:
                self.insert(parent, n, ref)
            if pos == "replace":
                self.remove(el)
        else:
            _js_dom_error(f"SyntaxError: The value provided ('{pos}') is not one of 'beforebegin', 'afterbegin', 'beforeend', or 'afterend'.")

    def adjacent_html(self, el, pos, html):
        self.adjacent_nodes(el, pos, self.parse_fragment(html))

    def adjacent(self, el, how, args):
        self.adjacent_nodes(el, how, [self.to_node(a) for a in args])

    # -- attributes ---------------------------------------------------------------------------------------------
    def attr(self, el, name):
        v = el.attributes.get(name)
        if name == "for" and v is None:
            v = el.attributes.get("for_")
        if v is None and name not in el.attributes:
            return None
        if v is False:
            return None
        if v is True or v is None:
            return ""
        if isinstance(v, dict):
            return "; ".join(f"{k}: {x}" for k, x in v.items())
        return str(v)

    def attr_names(self, el):
        return [k for k, v in el.attributes.items() if v is not False and k != "for_"]

    def set_attr(self, el, name, value):
        h = self.host
        if name == "style":
            el.attributes["style"] = h._parse_inline_style(value)
        else:
            el.attributes[name] = value
        if isinstance(el, h.input_):
            if name == "value":
                el.value = value
            elif name == "checked":
                el.checked = True
        elif isinstance(el, h.option) and name == "selected":
            sel = el.parent
            if isinstance(sel, h.select):
                sel.index = sel.options().index(el)
        self.restyle(el)

    def remove_attr(self, el, name):
        h = self.host
        el.attributes.pop(name, None)
        if isinstance(el, h.input_) and name == "checked":
            el.checked = False
        self.restyle(el)

    # -- queries -------------------------------------------------------------------------------------------------------------
    def chains(self, selector):
        h = self.host
        out = []
        for part in _jsre.split(r",(?![^(\[]*[)\]])", selector):
            part = part.strip()
            if part:
                c = h._parse_selector(part)
                if c is not None:
                    out.append(c)
        return out

    def matches(self, el, selector):
        return any(self.host._chain_matches(el, c) for c in self.chains(selector))

    def query(self, root, selector, first=False, include_self=False):
        if not selector.strip():
            _js_dom_error("SyntaxError: '' is not a valid selector.")
        chains = self.chains(selector)
        if not chains:
            return []
        out = []
        nodes = ([root] if include_self else []) + list(root.walk())
        for el in nodes:
            if any(self.host._chain_matches(el, c) for c in chains):
                out.append(el)
                if first:
                    break
        return out

    def by_tag(self, root, name, include_self=False):
        name = name.lower()
        nodes = ([root] if include_self else []) + list(root.walk())
        return [e for e in nodes if name == "*" or e.tag.lower() == name]

    def by_class(self, root, names):
        want = names.split()
        if not want:
            return []
        return [e for e in root.walk() if all(w in str(e.attributes.get("class") or "").split() for w in want)]

    def make_class_list(self, el):
        dom = self

        def tokens():
            return str(el.attributes.get("class") or "").split()

        def save(toks):
            dom.set_attr(el, "class", " ".join(toks))

        o = JSObject(_R.ObjectProto, "DOMTokenList")
        o.define(SYM_TO_STRING_TAG, "DOMTokenList", F_NONENUM | F_READONLY)

        def check(a):
            tok = to_string(a)
            if tok == "" or any(c.isspace() for c in tok):
                _js_dom_error("SyntaxError: The token provided ('" + tok + "') contains HTML space characters, which are not valid in tokens.")
            return tok

        def add(this, args):
            toks = tokens()
            for a in args:
                t = check(a)
                if t not in toks:
                    toks.append(t)
            save(toks)
            return UNDEF

        def remove(this, args):
            gone = {check(a) for a in args}
            save([t for t in tokens() if t not in gone])
            return UNDEF

        def toggle(this, args):
            t = check(_arg(args, 0))
            force = _arg(args, 1)
            toks = tokens()
            has = t in toks
            want = (not has) if force is UNDEF else to_boolean(force)
            if want and not has:
                toks.append(t)
                save(toks)
            elif has and not want:
                save([x for x in toks if x != t])
            return want

        def replace(this, args):
            old, new = check(_arg(args, 0)), check(_arg(args, 1))
            toks = tokens()
            if old not in toks:
                return False
            save([new if x == old else x for x in toks if x != new or x == old])
            return True

        for name, fn in (("add", add), ("remove", remove), ("toggle", toggle), ("replace", replace)):
            o.define(name, JSNative(name, fn, 1), F_HIDDEN)
        o.define("contains", JSNative("contains", lambda this, args: to_string(_arg(args, 0)) in tokens(), 1), F_HIDDEN)
        def item(this, args):
            i, toks = to_integer(_arg(args, 0)), tokens()
            return toks[int(i)] if 0 <= i < len(toks) else None
        o.define("item", JSNative("item", item, 1), F_HIDDEN)
        o.define("toString", JSNative("toString", lambda this, args: " ".join(tokens()), 0), F_HIDDEN)
        def for_each(this, args):
            fn = _need_callable(_arg(args, 0))
            for i, t in enumerate(tokens()):
                fn.call(_arg(args, 1), [t, float(i), o])
            return UNDEF
        o.define("forEach", JSNative("forEach", for_each, 1), F_HIDDEN)
        o.define(SYM_ITERATOR, JSNative("values", lambda this, args: js_make_iterator(iter(tokens())), 0), F_HIDDEN)
        o.define("length", JSAccessor(JSNative("length", lambda this, args: float(len(tokens())))), F_NONENUM)
        o.define("value", JSAccessor(JSNative("value", lambda this, args: " ".join(tokens())),
                                     JSNative("value", lambda this, args: (save(to_string(_arg(args, 0)).split()), UNDEF)[1])), F_NONENUM)
        return o

    # -- forms ------------------------------------------------------------------------------------------------------------------
    def form_of(self, el):
        h = self.host
        fid = el.attributes.get("form")
        if fid:
            f = self.root.getElementById(str(fid))
            if isinstance(f, h.form):
                return f
        node = el.parent
        while node is not None:
            if isinstance(node, h.form):
                return node
            node = node.parent
        return None

    def form_controls(self, form_el):
        h = self.host
        return [e for e in form_el.walk() if isinstance(e, (h.input_, h.select, h.textarea, h.button))]

    def radio_group(self, el):
        h = self.host
        name = el.attributes.get("name")
        scope = self.form_of(el) or self.root_of(el)
        if not name:
            return [el]
        return [e for e in scope.walk() if isinstance(e, h.input_) and e.kind == "radio" and e.attributes.get("name") == name]

    def check_radio(self, el):
        for r in self.radio_group(el):
            r.checked = r is el

    def label_control(self, lab):
        h = self.host
        fid = lab.attributes.get("for")
        if fid:
            c = self.root.getElementById(str(fid))
            return c if isinstance(c, (h.input_, h.select, h.textarea, h.button)) else None
        return next((e for e in lab.walk() if isinstance(e, (h.input_, h.select, h.textarea, h.button))), None)

    def will_validate(self, el):
        h = self.host
        if not isinstance(el, (h.input_, h.select, h.textarea)):
            return False
        if isinstance(el, h.input_) and el.kind in h.BUTTON_KINDS + ("hidden",):
            return False
        return not h._is_disabled(el) and not el.has_attr("readonly")

    def validation_message(self, el):
        h = self.host
        if not self.will_validate(el):
            return ""
        custom = getattr(el, "_js_custom_validity", "")
        if custom:
            return custom
        if isinstance(el, h.input_) and el.kind == "checkbox":
            return "this box must be ticked" if el.has_attr("required") and not el.checked else ""
        if isinstance(el, h.input_) and el.kind == "radio":
            group = self.radio_group(el)
            return "choose one of the options" if any(r.has_attr("required") for r in group) \
                and not any(r.checked for r in group) else ""
        if isinstance(el, h.select):
            return "choose an option" if el.has_attr("required") and not el.value else ""
        return el.problem(el.value) or ""

    def check_validity(self, el, report=False):
        h = self.host
        if isinstance(el, h.form):
            bad = next((c for c in self.form_controls(el) if self.validation_message(c)), None)
            if bad is not None:
                self._invalid(bad, report)
            return bad is None
        msg = self.validation_message(el)
        if msg:
            self._invalid(el, report)
        return not msg

    def _invalid(self, el, report):
        self.fire(el, "invalid")
        if report and self.on_invalid is not None:
            self.on_invalid(el, self.validation_message(el))

    def reset_form(self, form_el):
        if self.fire(form_el, "reset"):
            form_el.reset()
            self.mark()

    def submit(self, form_el, submitter=None, validate=True, fire_event=True):
        """Submit like a browser: validate, fire `submit` (cancelable), then call on_submit. True if it went through."""
        if validate and not (form_el.has_attr("novalidate") or (submitter is not None and submitter.has_attr("formnovalidate"))):
            bad = next((c for c in self.form_controls(form_el) if self.validation_message(c)), None)
            if bad is not None:
                self._invalid(bad, True)
                self.run_microtasks()
                return False
        if fire_event:
            ev = self.make_event("submit", {"submitter": self.wrap(submitter)})
            if not self.dispatch(form_el, ev):
                return False
        if self.on_submit is not None:
            self.on_submit(form_el, submitter)
        return True

    # -- events: dispatch ------------------------------------------------------------------------------------------------------
    def event_method(self, target, name, args):
        if name == "dispatchEvent":
            ev = _arg(args, 0)
            if not isinstance(ev, JSEvent):
                throw_error("TypeError", "Failed to execute 'dispatchEvent' on 'EventTarget': parameter 1 is not of type 'Event'.")
            if ev.dispatching:
                _js_dom_error("InvalidStateError: The event is already being dispatched.")
            ev.prevented = ev.stopped = ev.stopped_now = False
            return self.dispatch(target, ev)
        etype = to_string(_arg(args, 0))
        fn = _arg(args, 1)
        if not (is_callable(fn) or (isinstance(fn, JSObject) and is_callable(fn.get("handleEvent")))):
            return UNDEF
        opts = _arg(args, 2)
        capture = once = False
        if isinstance(opts, JSObject):
            capture, once = to_boolean(opts.get("capture")), to_boolean(opts.get("once"))
        else:
            capture = to_boolean(opts)
        key = (id(target), etype)
        recs = self.listeners.setdefault(key, [])
        if name == "addEventListener":
            if not any(r[0] is fn and r[1] == capture for r in recs):
                recs.append([fn, capture, once])
        else:
            recs[:] = [r for r in recs if not (r[0] is fn and r[1] == capture)]
        return UNDEF

    def set_on_handler(self, target, etype, fn):
        self.on_props[(id(target), etype)] = fn

    def make_event(self, etype, init=None, kind=None):
        init = dict(init or {})
        kind = kind or ("MouseEvent" if etype in _JS_MOUSE else "KeyboardEvent" if etype in _JS_KEY
                        else "FocusEvent" if etype in _JS_FOCUS else "InputEvent" if etype == "input"
                        else "SubmitEvent" if etype == "submit" else "Event")
        bubbles = init.pop("bubbles", etype not in _JS_NO_BUBBLE)
        cancelable = init.pop("cancelable", etype in _JS_CANCELABLE)
        extra = self._defaults(kind)
        for k, v in init.items():
            extra[k] = self.wrap(v) if isinstance(v, (self.host.Element, self.host.Text)) else _js_from_py(v)
        return JSEvent(self.event_protos[kind], etype, bubbles, cancelable, extra)

    def fire(self, target, etype, **init):
        """Dispatch a new event at `target` (an element, document or window). True if nobody cancelled it."""
        return self.dispatch(target, self.make_event(etype, init))

    def _path(self, target):
        if target is _WIN:
            return [_WIN]
        if target is _DOC:
            return [_DOC, _WIN]
        path, node = [], target
        while node is not None:
            path.append(node)
            node = node.parent
        if path[-1] is self.root:
            path += [_DOC, _WIN]
        return path

    def dispatch(self, target, ev):
        path = self._path(target)
        w = self.wrap(target)
        ev.props["target"] = ev.props["srcElement"] = w
        ev.dispatching = True
        self.depth += 1
        try:
            for node in reversed(path[1:]):
                if ev.stopped:
                    break
                self._fire_on(node, ev, 1, True)
            if not ev.stopped:
                self._fire_on(path[0], ev, 2, None)
            if ev.bubbles:
                for node in path[1:]:
                    if ev.stopped:
                        break
                    self._fire_on(node, ev, 3, False)
        finally:
            ev.dispatching = False
            ev.props["currentTarget"] = None
            ev.props["eventPhase"] = 0.0
            self.depth -= 1
        self.mark()
        if self.depth == 0:
            self.run_microtasks()
        return not ev.prevented

    def run_microtasks(self):
        _LOOP.run_microtasks()

    def _fire_on(self, node, ev, phase, capture):
        this = self.wrap(node)
        ev.props["currentTarget"] = this
        ev.props["eventPhase"] = float(phase)
        if capture is not True:
            handler = self._on_handler(node, ev.etype)
            if handler is not None:
                r = self._call(handler, this, ev)
                if r is False and ev.cancelable:
                    ev.prevented = True
                if ev.stopped_now:
                    return
        recs = self.listeners.get((id(node), ev.etype))
        if not recs:
            return
        for rec in list(recs):
            fn, cap, once = rec
            if (capture is True and not cap) or (capture is False and cap) or rec not in recs:
                continue
            if once:
                recs.remove(rec)
            if is_callable(fn):
                self._call(fn, this, ev)
            else:
                self._call(fn.get("handleEvent"), fn, ev)
            if ev.stopped_now:
                return

    def _call(self, fn, this, ev):
        try:
            return fn.call(this, [ev])
        except JSThrow as e:
            self.engine._uncaught(e.value)
        except RecursionError:
            self.engine._uncaught(make_error("RangeError", "Maximum call stack size exceeded"))
        return UNDEF

    def _on_handler(self, node, etype):
        if node is _WIN:
            fn = self.global_obj.get("on" + etype)
            if is_callable(fn):
                return fn
            if etype in _JS_BODY_WINDOW_EVENTS:                     # <body onload="..."> belongs to the window
                body = self.find_tag("body")
                code = body.attributes.get("on" + etype) if body is not None else None
                if isinstance(code, str) and code.strip():
                    return self._compile_inline(body, code, self.global_obj)
            return None
        key = (id(node), etype)
        if key in self.on_props:
            fn = self.on_props[key]
            return fn if is_callable(fn) else None
        if node is _DOC:
            return None
        code = node.attributes.get("on" + etype)
        if isinstance(code, str) and code.strip():
            return self._compile_inline(node, code, None)
        return None

    def _compile_inline(self, node, code, this):
        key = (id(node), code)
        fn = self.inline_cache.get(key)
        if fn is None:
            try:
                self.engine.ensure_polyfills(code)
                prog = js_parse("(function(event) {" + code + "\n})")
                fn = _EV.ev(prog.body[0].expr, self.engine.scope)
            except JSSyntaxError as e:
                self.engine._uncaught(make_error("SyntaxError", e.message))
                fn = False
            self.inline_cache[key] = fn
        if not fn:
            return None
        if this is None:
            return fn
        return JSBound(fn, this, [])

    # -- user actions (called by the UI layer) --------------------------------------------------------------------------------------
    def click(self, el):
        """Click an element the way a browser would, including what a click *does* (toggle, submit, follow ...)."""
        h = self.host
        if isinstance(el, (h.input_, h.button, h.select, h.textarea)) and h._is_disabled(el):
            return False
        kind = el.kind if isinstance(el, h.input_) else None
        before = None
        if kind == "checkbox":
            before = el.checked
            el.checked = not el.checked
        elif kind == "radio":
            before = [(r, r.checked) for r in self.radio_group(el)]
            self.check_radio(el)
        ev = self.make_event("click", {"detail": 1.0})
        if not self.dispatch(el, ev):
            if kind == "checkbox":
                el.checked = before
            elif kind == "radio":
                for r, state in before:
                    r.checked = state
            return False
        if kind == "checkbox":
            self.fire(el, "input")
            self.fire(el, "change")
        elif kind == "radio" and not any(r is el and state for r, state in before):
            self.fire(el, "input")
            self.fire(el, "change")
        is_button = isinstance(el, h.button) or (isinstance(el, h.input_) and el.kind in h.BUTTON_KINDS)
        if is_button:
            f = self.form_of(el)
            if el.kind == "submit" and f is not None:
                self.submit(f, el)
            elif el.kind == "reset" and f is not None:
                self.reset_form(f)
        elif isinstance(el, h.a) and el.attributes.get("href"):
            self.navigate(str(el.attributes["href"]))
        else:
            lab = el
            while lab is not None and not isinstance(lab, h.label):
                lab = lab.parent
            if lab is not None and not isinstance(el, (h.input_, h.select, h.textarea, h.button)):
                ctl = self.label_control(lab)
                if ctl is not None and ctl is not el:
                    self.click(ctl)
        return True

    def focus(self, el):
        if self.active is el:
            return
        old, self.active = self.active, el
        if old is not None:
            self.fire(old, "blur", relatedTarget=el)
            self.fire(old, "focusout", relatedTarget=el)
        self.fire(el, "focus", relatedTarget=old)
        self.fire(el, "focusin", relatedTarget=old)

    def blur(self, el):
        if self.active is el:
            self.active = None
            self.fire(el, "blur")
            self.fire(el, "focusout")

    def user_input(self, el, change=True):
        """The user edited a field: fire `input`, then `change` (a real browser fires change on leaving the field)."""
        self.fire(el, "input")
        if change:
            self.fire(el, "change")

    # -- scripts ------------------------------------------------------------------------------------------------------------------------------
    def _parse_html(self, this, args):
        """Parse markup into a detached element tree (for DOMParser); the page's own document is left alone."""
        h = self.host
        saved_document, saved_styles = getattr(h, "document", None), dict(h.STYLES)
        try:
            root = h.parse_html_to_terminal(to_string(_arg(args, 0)))
        finally:
            h.document = saved_document
            h.STYLES.clear()
            h.STYLES.update(saved_styles)
        return self.wrap(root)

    def _http_request(self, this, args):
        """Blocking request behind fetch() / XMLHttpRequest: (url, method, body, headers) -> a plain object."""
        url = _jsurlparse.urljoin(self.url, to_string(_arg(args, 0)))
        method = to_string(_arg(args, 1)).upper() if _arg(args, 1) is not UNDEF else "GET"
        body = _arg(args, 2)
        headers = {}
        hobj = _arg(args, 3)
        if isinstance(hobj, JSObject):
            for k in list(hobj.props):
                headers[k] = to_string(hobj.props[k])
        status, text, final, rheaders = 0, "", url, {}
        u = _jsurlparse.urlsplit(url)
        try:
            if u.scheme in ("http", "https") and self.http_hook is not None:
                data = None if body in (None, UNDEF) else to_string(body)
                status, text, final, rheaders = self.http_hook(url, method, data, headers)
            elif u.scheme in ("http", "https"):
                data = None if body in (None, UNDEF) else to_string(body).encode()
                req = _jsurlreq.Request(url, data=data, method=method, headers={"User-Agent": getattr(self.host, "USER_AGENT", "JSEngine"), **headers})
                try:
                    resp = _jsurlreq.urlopen(req, timeout=10)
                except _jsurlerr.HTTPError as exc:
                    resp = exc
                with resp:
                    status, final = resp.status if hasattr(resp, "status") else resp.code, resp.geturl()
                    rheaders = {k.lower(): v for k, v in resp.headers.items()}
                    text = resp.read().decode("utf-8", "replace")
            elif u.scheme in ("file", ""):
                text = self.read_resource(url)
                status = 200 if text is not None else 404
                text = text or ""
            else:
                raise OSError("unsupported scheme " + u.scheme)
        except Exception as exc:
            return js_obj(ok=False, status=0.0, statusText=str(exc), url=url, body="", headers=js_obj(), error=True)
        return js_obj(ok=200 <= status < 300, status=float(status), statusText="OK" if status == 200 else "", url=final,
                      body=text, headers=js_obj(**rheaders), error=False)

    def read_resource(self, src):
        """Text of a script URL: data: URIs, local files (relative to the page), http(s). None if it can't be read."""
        try:
            if src.startswith("data:"):
                meta, _, payload = src[5:].partition(",")
                if meta.endswith(";base64"):
                    return _jsbase64.b64decode(payload + "=" * (-len(payload) % 4)).decode("utf-8", "replace")
                return _jsurlparse.unquote(payload)
            full = _jsurlparse.urljoin(self.url, src)
            u = _jsurlparse.urlsplit(full)
            if u.scheme in ("http", "https"):
                with _jsurlreq.urlopen(full, timeout=10) as resp:
                    return resp.read().decode("utf-8", "replace")
            if u.scheme == "file" or not u.scheme:
                path = _jsurlparse.unquote(u.path) if u.scheme == "file" else src.split("?")[0].split("#")[0]
                if u.scheme != "file" and not _jsos.path.isabs(path):
                    path = _jsos.path.join(self.base_dir, path)
                if u.scheme == "file" and _jsos.name == "nt" and path[:1] == "/" and path[2:3] == ":":
                    path = path[1:]
                with open(path, "r", encoding="utf-8", errors="replace") as fh:
                    return fh.read()
        except (OSError, ValueError):
            pass
        return None

    def fetch_script(self, src, root=None):
        """(text, final address, error message) for a script address. Relative and root-relative addresses are resolved
        against the page (or <base>), several likely places are tried, and failures are described like a browser would."""
        src = str(src).strip()
        if src.startswith("data:"):
            text = self.read_resource(src)
            return (text, src, None) if text is not None else (None, None, f"Failed to load script: {src[:60]}")
        root = root or self.base or self.url
        finder = getattr(self.host, "candidate_urls", None)
        candidates = finder(src, root) if finder else [_jsurlparse.urljoin(root, src)]
        problems = []
        for full in candidates:
            u = _jsurlparse.urlsplit(full)
            try:
                if u.scheme in ("http", "https"):
                    if self.http_hook is not None:
                        status, text, final, _ = self.http_hook(full, "GET", None, {"Accept": "*/*"})
                    else:
                        with _jsurlreq.urlopen(full, timeout=10) as resp:
                            status, text, final = resp.status, resp.read().decode("utf-8", "replace"), full
                    if 200 <= status < 300:
                        return text, final, None
                    problems.append((full, f"the server responded with a status of {status}"))
                elif u.scheme == "file":
                    path = _jsos.path.normpath(_jsurlreq.url2pathname(_jsurlparse.unquote(u.path)))
                    with open(path, "r", encoding="utf-8-sig", errors="replace") as fh:
                        return fh.read(), full, None
                else:
                    problems.append((full, f"unsupported address scheme '{u.scheme}'"))
            except OSError as exc:
                problems.append((full, getattr(exc, "strerror", None) or getattr(exc, "reason", None) or str(exc)))
            except Exception as exc:
                problems.append((full, str(exc)))
        first = problems[0] if problems else (src, "could not be read")
        others = [p[0] for p in problems[1:3]]
        return None, None, (f"Failed to load script: {first[0]} ({first[1]})" + (f"; also tried {', '.join(others)}" if others else ""))

    def run_script(self, el):
        """Run one <script> element (once). Inline code, src=, data: URIs; modules and data blocks are skipped."""
        if getattr(el, "_js_ran", False):
            return
        el._js_ran = True
        kind = str(el.attributes.get("type") or "").split(";")[0].strip().lower()
        if kind == "importmap":
            self._read_import_map(el)
            return
        if kind == "module":
            if self._collecting_modules:
                self._deferred_modules.append(el)               # module scripts run after the page's classic scripts, in order
            else:
                self.run_module_script(el)
            return
        if kind not in _JS_SCRIPT_TYPES or el.has_attr("nomodule"):
            return
        src = el.attributes.get("src")
        if src and src is not True:
            code, _final, problem = self.fetch_script(str(src))
            if code is None:
                self._console_sink("error", problem)
                self.fire(el, "error")
                return
        else:
            code = el.text_content()
        if len(code) > MAX_SCRIPT_CHARS:                         # a framework bundle this interpreter could never get through in time
            self._console_sink("warn", f"Skipped a {len(code):,}-character script ({str(src)[:80] if src else 'inline'}): over the {MAX_SCRIPT_CHARS:,} limit")
            return
        previous, self.current_script = self.current_script, el
        try:
            self.engine.script_name = (str(src)[:100] if src and src is not True else "inline script")
            self.engine.run(code)
        except JSBudgetExceeded:
            raise
        except Exception as exc:                                 # a bug in this interpreter must not blank the page: report it, go on
            self._console_sink("error", f"Uncaught InternalError: {type(exc).__name__}: {exc}"
                                        f" (in {str(src)[:80] if src and src is not True else 'an inline script'})")
        finally:
            self.current_script = previous
        if src and src is not True:
            self.fire(el, "load")
        self.mark()

    def _module_source(self, spec, referrer, key):
        """(text, final address, error) for a module: the same search a script gets (relative, root-relative, <base>)."""
        raw = self.engine.__dict__.get("_mapped_raw", {}).get(key)
        if raw is not None and raw.startswith(("/", "./", "../")):
            return self.fetch_script(raw, root=self.base or self.url)            # an import-map target: same search as a <script src>
        src = spec if spec.startswith(("./", "../", "/")) else key
        return self.fetch_script(src, root=referrer)

    def _read_import_map(self, el):
        try:
            import json as _json
            data = _json.loads(el.text_content() or "{}")
        except ValueError as exc:
            self._console_sink("error", f"Failed to parse import map: {exc}")
            return
        merged = self.engine.import_map or {"imports": {}, "scopes": {}}
        merged["imports"].update(data.get("imports") or {})
        for scope, table in (data.get("scopes") or {}).items():
            merged["scopes"].setdefault(scope, {}).update(table)
        self.engine.import_map = merged

    def run_module_script(self, el):
        """<script type="module">: an inline module, or src= loaded (with everything it imports) as a module."""
        src = el.attributes.get("src")
        previous, self.current_script = self.current_script, None
        try:
            if src and src is not True:
                ok = self.engine.import_module(str(src), self.base or self.url) is not None
                self.fire(el, "load" if ok else "error")
            else:
                self._inline_modules += 1
                self.engine.run_module_source(el.text_content(), f"{(self.url or '').split('#')[0]}#inline-module-{self._inline_modules}")
        finally:
            self.current_script = previous
        self.mark()

    def run_scripts(self):
        self._collecting_modules = True
        try:
            for el in [e for e in self.root.walk() if isinstance(e, self.host.script)]:
                self.run_script(el)
        finally:
            self._collecting_modules = False
        pending, self._deferred_modules = self._deferred_modules, []
        for el in pending:
            self.run_module_script(el)

    def start(self):
        """Run every <script> in document order, then fire DOMContentLoaded and load, like a page loading.
        All of it must fit in SCRIPT_BUDGET seconds; a page that needs more is shown as it stands."""
        self.ready_state = "loading"
        try:
            with js_time_budget(SCRIPT_BUDGET):
                self.run_scripts()
                self.ready_state = "interactive"
                self.fire(_DOC, "DOMContentLoaded")
                self.ready_state = "complete"
                self.fire(_WIN, "load")
                self.run_microtasks()
        except JSBudgetExceeded:
            self._budget_hit("while the page loaded")
        self.ready_state = "complete"

    def _budget_hit(self, when):
        self._console_sink("warn", f"Scripts stopped: they ran for more than {SCRIPT_BUDGET:g}s {when}. The page is shown as it is.")
        _LOOP.reset()                                   # whatever the page still had queued is dropped
        self.mark()

    def run(self, code, raise_errors=False):
        """Run extra JavaScript in the page's global scope."""
        r = self.engine.run(code, raise_errors)
        self.mark()
        return r

    # -- the UI loop ---------------------------------------------------------------------------------------------------------------------------
    def pump(self):
        """Run what's due (timers, promise jobs). Returns True if the page changed and should be redrawn."""
        try:
            with js_time_budget(TICK_BUDGET):
                self.engine.tick()
        except JSBudgetExceeded:
            self._budget_hit("in one go")
        return self.take_dirty()

    def settle(self, max_ms=10000.0):
        """Fast-forward through all pending timers (virtual time), e.g. for non-interactive rendering."""
        try:
            with js_time_budget(SCRIPT_BUDGET):
                self.engine.run_until_idle(max_ms)
        except JSBudgetExceeded:
            self._budget_hit("while settling")
        return self.take_dirty()

    def take_dirty(self):
        changed, self.dirty = self.dirty, False
        if changed and self.on_change is not None:
            self.on_change()
        return changed


def attach_dom(document, host=None, **options):
    """Give `document` (the root element from the renderer) a JavaScript engine. Returns a JSDom; call .start()."""
    return JSDom(document, host, **options)
