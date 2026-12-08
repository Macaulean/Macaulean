#!/usr/bin/env python3
"""Compare M2Core's parser with a real Macaulay2 through `disassemble`.

Each source is wrapped as a function body, which M2 parses, binds and compiles
without evaluating. `disassemble` then shows how it was grouped. M2Core's tree is
lowered the way `d/convertr.d` lowers it, variables are made anonymous on both
sides, and the two are compared. Acceptance is compared too: M2Core must reject
a source exactly when M2 reports a syntax or lexical error (errors that only the
binder raises count as accepted).

Case sets (default: the first three and `toplevel`):
  hand     a fixed list
  pairs    every pair of operators and keyword forms
  fuzz     random token strings (acceptance) and random expressions (grouping)
  toplevel random newlines in top-level text: statement splitting
  programs every statement of the stage programs (MacauleanTest/M2Core/programs)
  corpus   every statement of a `m2core-parse --dump` file (--dump FILE)

usage: diff_grouping.py [--sets hand,pairs,fuzz,toplevel] [--seed N] [--count N]
                        [--parser PATH] [--m2 M2] [--dump FILE --m2-src DIR]
"""
import argparse, collections, json, os, random, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, "..", ".."))

# --- S-expressions ----------------------------------------------------------

TOKEN = re.compile(r'''\s*("(?:[^"\\]|\\.)*"|'[()]|\(\*\)=?|\(|\)|[^\s()"]+)''', re.S)


def read_sexpr(text):
    stack, top = [], []
    for tok in TOKEN.findall(text):
        if tok == "(":
            stack.append(top)
            top = []
        elif tok == ")":
            done, top = top, stack.pop()
            top.append(done)
        else:
            top.append(tok)
    assert not stack and len(top) == 1, text[:200]
    return top[0]


def show(x):
    return x if isinstance(x, str) else "(" + " ".join(show(y) for y in x) + ")"


# --- M2Core tree -> disassemble form (d/convertr.d) -------------------------

NULL = ["null"]
PREFIX_ONLY_HEADS = {"paren": "sequence", "brace": "list", "bracket": "array",
                     "angle": "angleBarList"}
QUOTES = {"symbol", "global", "threadLocal", "local"}


def augmented_operators():
    with_method = """<< >> || <==> |- ?? ==> ===> | ^^ & .. ..< - + ++ ** * \\\\ / \\ % //
      @ @@ @@? ~ |_ ^ _ ^** · ⊠ ⧢""".split()
    return {op + "=" for op in with_method}


AUGMENTED = augmented_operators()
POSTFIX = {"(*)", "^~", "_~", "_*", "^*", "!", "^!", "_!"}


def number(text):
    if re.fullmatch(r"0[bB][01]+", text):
        return str(int(text[2:], 2))
    if re.fullmatch(r"0[oO][0-7]+", text):
        return str(int(text[2:], 8))
    if re.fullmatch(r"0[xX][0-9a-fA-F]+", text):
        return str(int(text[2:], 16))
    if re.fullmatch(r"[0-9]+", text):
        return str(int(text))
    return "#real"


def flatten(t, sep):
    """makeCodeSequence"""
    if isinstance(t, list) and t and t[0] == sep:
        if len(t) == 3:
            return flatten(t[1], sep) + flatten(t[2], sep)
        if len(t) == 2:
            return [NULL] + flatten(t[1], sep)
    if t == "_":
        return [NULL]
    return [convert(t)]


def unseq(c):
    if c[0] == "sequence" and len(c) == 2:
        return c[1]
    return c


def convert(t):
    return unseq(convert0(t))


def clauses(parts):
    return {p[0]: p[1] for p in parts}


def opt(d, key):
    return convert(d[key]) if key in d else NULL


def convert0(t):
    if isinstance(t, str):
        if t == "_":
            return NULL
        if t.startswith('"'):
            return "#string"
        if t[0].isdigit() or (t[0] == "." and len(t) > 1 and t[1].isdigit()):
            return number(t)
        return ["V"]
    head, args = t[0], t[1:]
    if head in PREFIX_ONLY_HEADS:
        items = flatten(args[0], ",") if args else []
        return [PREFIX_ONLY_HEADS[head]] + items
    if head == "adj":
        return ["adjacent", convert(args[0]), convert(args[1])]
    if head == "->":
        return ["function", convert(args[1])]
    if head in QUOTES:
        return ["sym", args[0].lstrip("'")]
    if head == "if":
        return ["if", convert(args[0]), convert(args[1]),
                convert(args[2]) if len(args) > 2 else NULL]
    if head == "try":
        d = clauses(args[1:])
        return ["try", convert(args[0]), opt(d, "then"), opt(d, "else")]
    if head == "catch":
        return ["catch", convert(args[0])]
    if head == "while":
        d = clauses(args[1:])
        return ["while", convert(args[0])] + [[k, convert(d[k])] for k in ("list", "do") if k in d]
    if head == "for":
        d = clauses(args[1:])
        return ["for"] + [opt(d, k) for k in ("in", "from", "to", "when", "list", "do")]
    if head == "new":
        d = clauses(args[1:])
        return ["new", convert(args[0])] + [[k, convert(d[k])] for k in ("of", "from") if k in d]
    if len(args) == 1:
        if head in (",", ";"):
            return [{",": "sequence", ";": "semi"}[head]] + flatten(t, head)
        return ["1-OP", head, convert(args[0])]
    lhs, rhs = args
    if head in (".", ".?"):
        return ["2-OP", head, convert(lhs), ["sym", rhs]]
    if head == ",":
        return ["sequence"] + flatten(t, ",")
    if head == ";":
        return ["semi"] + flatten(t, ";")
    if head in ("=", ":="):
        return assignment(head, lhs, rhs)
    if head in AUGMENTED:
        return ["augmented-assign", head, convert(lhs), convert(rhs)]
    return ["2-OP", head, convert(lhs), convert(rhs)]


def assignment(op, lhs, rhs):
    r = convert(rhs)
    if isinstance(lhs, str):
        return ["assign", r]
    head, args = lhs[0], lhs[1:]
    if head in PREFIX_ONLY_HEADS:                          # any kind of bracket
        n = len(flatten(args[0], ",")) if args else 0
        return ["parallel-assign", str(n), r]
    if head == "adj":
        return ["OP", op, ["sym", "SPACE"], convert(args[0]), convert(args[1]), r]
    if head == "new":
        d = clauses(args[1:])
        cls = convert(args[0])
        if "of" not in d:
            if "from" not in d:
                return ["2-OP", "NewMethod", cls, r]
            return ["3-OP", "NewFromMethod", cls, convert(d["from"]), r]
        if "from" not in d:
            return ["3-OP", "NewOfMethod", cls, convert(d["of"]), r]
        return ["OP", "NewOfFromMethod", cls, convert(d["of"]), convert(d["from"]), r]
    if len(args) == 1:                                     # unary or postfix
        return ["3-OP", op, ["sym", head], convert(args[0]), r]
    a, b = args
    if op == "=" and head == "#":
        return ["3-OP", "=", convert(a), convert(b), r]
    if op == "=" and head == ".":
        return ["3-OP", "=", convert(a), ["sym", b], r]
    return ["OP", op, ["sym", head], convert(a), convert(b), r]


# --- M2's disassemble output -> the same form -------------------------------

def normalize(x):
    if isinstance(x, str):
        return "#string" if x.startswith('"') else x
    if not x:
        return []
    head = x[0]
    if head in ("local-fetch", "global-fetch", "thread-fetch"):
        return ["V"]
    if head in ("local", "global", "thread") and len(x) > 1:
        return ["sym", x[1].lstrip("'")]
    if head == "local-assign":
        return ["assign", normalize(x[3])]
    if head == "global-assign":
        return ["assign", normalize(x[2])]
    if head == "function":
        return ["function", normalize(x[-1])]
    if head == "augmented-assign":
        return ["augmented-assign", x[1], normalize(x[2]), normalize(x[3])]
    if head == "parallel-assign":
        return ["parallel-assign", str(len(x[1])), normalize(x[2])]
    if head == "if":
        return ["if", normalize(x[1]), normalize(x[3]), normalize(x[5])]
    if head == "for":                      # for in: c from: c ...
        return ["for"] + [normalize(c) for c in x[2::2]]
    if head == "while":
        return ["while", normalize(x[1])] + [[x[i][:-1], normalize(x[i + 1])]
                                             for i in range(2, len(x), 2)]
    if head == "new":
        return ["new", normalize(x[1])] + [[x[i][:-1], normalize(x[i + 1])]
                                           for i in range(2, len(x), 2)]
    if head in ("1-OP", "2-OP", "3-OP", "OP"):
        return [head, x[1]] + [normalize(c) for c in x[2:]]
    return [normalize(c) for c in x]


def matches(ours, theirs):
    if ours == "#real":                    # M2 prints reals with %g
        return isinstance(theirs, str)
    if isinstance(ours, str) or isinstance(theirs, str):
        return ours == theirs
    return len(ours) == len(theirs) and all(map(matches, ours, theirs))


# --- synonyms (m2/exports.m2) ------------------------------------------------

SYNONYMS = {}


def load_synonyms(m2_src):
    """`export {"gens" => "generators", …}`: M2 prints the target's name."""
    text = open(os.path.join(m2_src, "m2", "exports.m2"), encoding="utf-8").read()
    block = text[text.index("-- synonyms:"):]
    block = block[:block.index("\n}")]
    SYNONYMS.update(re.findall(r'"([^"]+)"\s*=>\s*"([^"]+)"', block))


def resolve(t):
    """Replace synonyms in a tree by their targets."""
    if isinstance(t, str):
        return SYNONYMS.get(t, t)
    return [resolve(x) for x in t]


# --- running the two parsers ------------------------------------------------

BIND_ERRORS = [
    "expected single identifier", "flagged symbol", "symbol already present",
    "undefined symbol", "expected symbol", "expected function parameter",
    "syntax error: expected function parameter", "syntax error: parallel assignment",
    "duplicate symbol in parameter list", "expected parenthesized argument list",
    "parallel assignment expected symbol", "expected a symbol to left of",
    "can't assign a method", "can't assign a value",
    "left hand side of assignment inappropriate", "expected a symbol to right of",
]


def run_ours(parser, work, sources):
    path = os.path.join(work, "batch.bin")
    with open(path, "wb") as f:
        f.write("\0".join(sources).encode("utf-8", "surrogateescape"))
    out = subprocess.run([parser, "--batch", path], capture_output=True, check=True).stdout
    blocks = out.decode("utf-8", "replace").split("%%\n")[:-1]
    assert len(blocks) == len(sources), (len(blocks), len(sources))
    return [b.rstrip("\n") for b in blocks]


def run_m2(m2, work, sources):
    """Returns per source ("ok", disassembly), ("bind", msg) or ("reject", msg)."""
    results = []
    for start in range(0, len(sources), 2000):
        chunk = sources[start:start + 2000]
        script = []
        for i, src in enumerate(chunk):
            path = os.path.join(work, f"case{i}.m2")
            with open(path, "wb") as f:
                f.write(src.encode("utf-8", "surrogateescape"))
            script.append(f'stderr << "@@{i}@@" << endl;\n'
                          f'stderr << "@@=" << disassemble value get "{path}" << endl;\n')
        script.append("stderr << \"@@end@@\" << endl; exit 0\n")
        run = subprocess.run(
            [m2, "-q", "--silent", "--no-readline", "--no-debug"],
            input="".join(script).encode(), capture_output=True, cwd=work, timeout=1800)
        text = run.stderr.decode("utf-8", "replace")
        pieces = re.split(r"@@(\d+)@@\n", text.split("@@end@@")[0])
        got = {int(pieces[i]): pieces[i + 1] for i in range(1, len(pieces), 2)}
        for i in range(len(chunk)):
            piece = got.get(i)
            if piece is None:
                results.append(("lost", ""))
                continue
            at = piece.find("@@=")
            # warnings may be printed between the marker and the result
            start_of_code = piece.find("(function", at) if at >= 0 else -1
            # 1.25.11's `local` reports a bad argument but carries on
            if start_of_code >= 0 and "error: syntax error" not in piece:
                results.append(("ok", piece[start_of_code:].strip()))
                continue
            errors = re.findall(r"error: (.*)", piece)
            first = errors[0] if errors else piece.strip()[:200]
            kind = "bind" if any(first.startswith(e) for e in BIND_ERRORS) else "reject"
            results.append((kind, first))
    return results


# --- case sets --------------------------------------------------------------

# Operators that differ between 1.25.11 (the installed oracle) and 1.26.06 are
# left out of the generated cases: `~`, `~=`, `try … except`, `trap`, `finish`.
BINARY = """; , := = <- -> => >> << |- ===> <=== <==> ==> <== or ?? xor and < > <= >= === ==
  ? =!= != || : | ^^ & .. ..< - + ++ · ** ⊠ ⧢ \\\\ * / \\ % // @ SPACE @@ @@? ^ ^> ^>= ^< ^<=
  ^** |_ _ _> _>= _< _<= # #? . .? += -= *= |= ??= ..<= ||= >>= <<= ·= ^**=""".split()
BINARY = [b for b in BINARY if b != "·="]            # lexed differently by 1.25.11
PREFIX = ["-", "+", "*", "#", "<<", "|-", "<===", "<==", "??", "not", "<", ">", "<=", ">=", "?",
          ",", "return", "break", "continue", "throw", "step", "time", "timing", "elapsedTime",
          "elapsedTiming", "profile", "shield", "breakpoint", "TEST", "catch"]
KEYWORD_FORMS = [
    "if {0} then {1}", "if {0} then {1} else {2}", "while {0} do {1}", "while {0} list {1}",
    "while {0} list {1} do {2}", "for i do {0}", "for i in {0} do {1}",
    "for i from {0} to {1} list {2}", "for i to {0} when {1} do {2}", "new {0}", "new {0} of {1}",
    "new {0} from {1}", "new {0} of {1} from {2}", "try {0}", "try {0} then {1}",
    "try {0} else {1}", "try {0} then {1} else {2}", "symbol {0}", "global {0}", "local {0}",
    "{0} -> {1}", "({0}, {1}) -> {2}",
]
OPERANDS = ["a", "b", "c"]

HAND = [
    "-2^2", "2^3^2", "f f 3 + 1", "new T from {1} + new T from {2}", "-x^2 + 1", "f x y",
    "f(x)(y)", "f x^2", "f x!", "a - b c", "a b - c", "a * b c", "f -1", "#f x", "-f x",
    "a*f[x]", "f[x]", "a + f[x]", "f<|x|>", "a^~ b", "a!^b", "a^b!", "x (*)", "x(*)",
    "(1,2,)", "(,1)", "(a;)", "(1,,2)", "(a; b, c)", "()", "{}", "[]", "<||>", "{(a)}",
    "((a,b))", "(a)", "x -> y -> x+y", "f = x -> x, 1", "-> 1", "-a*b", "-a+b", "-a!",
    "not a == b", "not a and b", "<<a<<b", "a not b", "a?b:c", "a:b:c", "a\\b\\c", "a@b@c",
    "a=>b=>c", "a>>b>>c", "a<b<c", "a_b_c", "a.b.c", "a#b#c", "a.?b", "1..3", "1. .. 3",
    "x.5", "2x", ".5 + 1.", "1e3 + 1p100 + 1.5p100e2", "0x1F + 0b101 + 0o17 + 007", "0b1",
    "0b", "0xg", "1ee", "1p", "1e+", '"a\\nb" | ///c"d\\e///', "///a////b///", "///a/////",
    "/////// ", "x -- c\n + y", "x -* c *- + y", "-* a -* b *- c", "-* a **- b *- c",
    "-* a ***- c", "a SPACE b", "SPACE", "symbol SPACE", "symbol +", "symbol (", "symbol 1",
    'symbol "x"', "symbol if", "symbol symbol", "symbol x y", "symbol x_1",
    "global x = 1", "if a then b\nelse c", "(f\n x)", "(f\n + x)", "{a,\n b}", "f\n(x)",
    "(a\n b)", "(a;\n b)", "(a +\n b)", "return", "(return; 1)", "return a, b",
    "time a, b", "elapsedTime a; b", "a = b = c", "a := b -> c", "a -> b := c",
    "if a then b = c", "x = if a then b else c = d", "(if a then b) else c",
    "for i from 1 to 3 do i, 4", "a + new b + c", "new a === new b", "new a of b of c",
    "try a + b then c d", "a + try b else c + d", "x -> return x", "a ? b ? c",
    "a || b || c | d | e", "a = for i in b list i^2", "if a then (b; c;) else d",
    "while true do (x = x + 1; if x > 3 then break x)", "f x := x", "T _ ZZ := f",
    "- T := f", "T ! := f", "new T from ZZ := f", "a#b = c", "a.b = c", "a_(b,c) = d",
    "(a,b) = c", "a if b then c", "f new T", "f symbol x", "a b c d", "a b ^ c d",
    "a ^ b c", "a . b c", "a # b c", "a @@ b c", "a b @@ c", "- a b", "# a ^ b",
    "# a b ^ c", "a # - b", "a ^ - b", "a ^ # b c", "?? a ?? b", "<= a <= b",
    "a < = b", "a <- b <- c", "a |- b |- c", "<=== a ===> b", "<== a <==> b ==> c",
    "a $", "a '", "'a", "$a", "a`b", '"abc', '"a\\qb"', '"\\x4"', '"\\u00e9\\101"',
    "///abc", "-* abc", "a )", "( a", "{ a )", "a then", "then a", "a else b", "if a b",
    "while a b", "for a b", "try a except b", "a ! ! b", "a , , b", "a ;; b", ";a",
    "x∞ + ∞", "α β γ", "a·b ⊠ c ⧢ d", "a→b", "× a", "x'' y$1", "a<|b|>c", "a|b|>",
    "x -> x^*", "a ^* _* ^~ _~ !", "a ^! _!", "a _! b", "a ===b =!= c != d",
    # every synonym of a keyword that Core exports, against its precedence
    "a ⊗ b ⊗ c + d", "a ← b ← c", "a → b → c", "a ⇒ b ⇒ c", "a ≠ b ≠ c", "a ⊕ b ⊕ c * d",
    "a ≪ b ≪ c", "a ≫ b ≫ c", "a ∧ b ∧ c == d", "a ∨ b ∨ c and d", "a ≤ b ≤ c", "a ≥ b ≥ c",
    "a ⊢ b ⊢ c", "⊢ a", "≪ a", "≤ a b", "≥ a", "threadVariable x", "threadLocal x",
    "gens a + det b", "ℤ a ∞",
]


def wrap(body):
    return "(a,b,c,d,e,f,i) -> (" + body + "\n)"


def pair_cases():
    cases = []
    a, b, c = OPERANDS
    j = " ".join
    for p in BINARY:
        for q in BINARY:
            cases.append(j([a, p, b, q, c]))
    for u in PREFIX:
        for q in BINARY:
            cases += [j([u, a, q, b]), j([a, q, u, b])]
        for v in PREFIX:
            cases.append(j([u, v, a]))
        for z in sorted(POSTFIX):
            cases.append(j([u, a + " " + z]))
        cases += [j([u, a, b]), j([a, u, b]), u, j([a, u]), j([u, "(" + a + ")", b])]
    for z in sorted(POSTFIX):
        for q in BINARY:
            cases += [j([a, z, q, b]), j([a, q, b, z])]
        cases += [j([a, b, z]), j([a, z, b]), a + z, a + z + b]
    for q in BINARY:
        cases += [j([a, b, q, c]), j([a, q, b, c]), j([a, q, "(" + b + ")", c]),
                  j([a, q, "[" + b + "]"]), j([a, "[" + b + "]", q, c]), a + q + b,
                  j([a, q]), j([q, a])]
        for form in KEYWORD_FORMS:
            k = form.format("x", "y", "z")
            if k.startswith(("symbol", "global", "local")):
                k = k.split()[0] + " " + a
            cases += [j([k, q, b]), j([a, q, k])]
    for form in KEYWORD_FORMS:
        for other in KEYWORD_FORMS:
            if form.startswith(("symbol", "global", "local")):
                continue
            inner = other.format("x", "y", "z")
            cases.append(form.format(inner, "b", "c"))
            cases.append(form.format("a", inner, "c"))
        k = form.format("a", "b", "c")
        cases += [k, "f " + k, k + " d", k + "\n else d", k + " else d", k + " do d",
                  "(" + k + ") d"]
    return cases


SOUP = (["a", "b", "c", "1", "2.5", '"s"'] * 6
        + [x for x in BINARY] + PREFIX + sorted(POSTFIX)
        + ["(", ")", "{", "}", "[", "]", "<|", "|>"] * 4
        + ["if", "then", "else", "while", "do", "list", "for", "in", "from", "to", "when", "new",
           "of", "try", "symbol", "local"] * 2 + ["\n"] * 8)


def soup_cases(rng, count):
    return [" ".join(rng.choice(SOUP) for _ in range(rng.randint(2, 9))) for _ in range(count)]


def random_expr(rng, depth):
    if depth <= 0 or rng.random() < 0.25:
        return rng.choice(["a", "b", "c", "1", "2", '"s"'])
    def e():
        return random_expr(rng, depth - 1)
    nl = rng.choice([" ", " ", " ", "\n"])
    k = rng.randrange(9)
    if k <= 2:
        return e() + " " + rng.choice(BINARY) + nl + e()
    if k == 3:
        return rng.choice(PREFIX) + " " + e()
    if k == 4:
        return e() + " " + rng.choice(sorted(POSTFIX))
    if k == 5:
        return e() + " " + e()
    if k == 6:
        o, c = rng.choice([("(", ")"), ("{", "}"), ("[", "]"), ("<|", "|>")])
        return o + nl + e() + nl + c
    form = rng.choice(KEYWORD_FORMS)
    if form.startswith(("symbol", "global", "local")):
        return form.split()[0] + " " + rng.choice("abc")
    return form.format(e(), e(), e())


# Statements that are harmless to evaluate, for the top-level newline rules.
FORMS = ["1 + 2", "- 3", "{ 1 , 2 }", "( 1 ; 2 )", "1 , 2", "if false then 1 else 2",
         "if true then 1", "try 1 else 2", "try 1 then 2 else 3", "while false do 1",
         "while false list 1 do 2", "for i from 1 to 2 list i do 3", "for i in { 1 } do i",
         "new MutableHashTable from { }", "new Type of HashTable", "qx = 1", "qy -> qy",
         "catch 1", "not true", "symbol qz", "print 1", "[ 1 ]", "1 .. 3", "5 !",
         "elapsedTiming 1", "( if false then 1\n else 2 )", "( 1 +\n 2 )"]


def toplevel_cases(rng, count):
    cases = []
    for _ in range(count):
        words = []
        for k in range(rng.randint(1, 3)):
            words += ([rng.choice([";", "\n"])] if k else []) + rng.choice(FORMS).split(" ")
        text = ""
        for w in words:
            text += ("\n" if text and rng.random() < 0.2 else " " if text else "") + w
        cases.append(text)
    return cases


def toplevel_m2(m2, work, cases):
    """Per case: (number of statements read, whether M2 reported a syntax error).
    Each case is `input` from a file, so that an error ends only that case, and
    the statements read are counted by the change of `lineNumber`."""
    cases = ["1"] + cases                       # calibrates the count
    script = []
    for i, case in enumerate(cases):
        path = os.path.join(work, f"top{i}.m2")
        with open(path, "w") as f:
            f.write(case + "\n")
        script.append(f'stderr << "@@{i} " << lineNumber << "@@" << endl;\ninput "{path}"\n')
    script.append(f'stderr << "@@{len(cases)} " << lineNumber << "@@" << endl;\nexit 0\n')
    run = subprocess.run([m2, "-q", "--silent", "--no-readline", "--no-debug"],
                         input="".join(script).encode(), capture_output=True, cwd=work,
                         timeout=1800)
    text = run.stderr.decode("utf-8", "replace")
    pieces = re.split(r"@@(\d+) (\d+)@@\n", text)
    marks = {int(pieces[i]): (int(pieces[i + 1]), pieces[i + 2])
             for i in range(1, len(pieces), 3)}
    offset = marks[1][0] - marks[0][0] - 1
    results = []
    for i in range(1, len(cases)):
        if i not in marks or i + 1 not in marks:
            results.append(None)
            continue
        line, output = marks[i]
        bad = re.search(r"error: (syntax error|missing semicolon|expected \")", output)
        results.append((marks[i + 1][0] - line - offset, bool(bad)))
    return results


def compare_toplevel(parser, m2, work, cases, verbose):
    ours = run_ours(parser, work, cases)
    stats = collections.Counter()
    failures = []
    for case, block, theirs in zip(cases, ours, toplevel_m2(m2, work, cases)):
        lines = block.split("\n") if block else []
        rejected = any(l.startswith("error ") for l in lines)
        if theirs is None:
            stats["MISMATCH no answer from M2"] += 1
            failures.append((case, block, theirs))
        elif rejected and theirs[1]:
            stats["both reject"] += 1
        elif not rejected and not theirs[1] and len(lines) == theirs[0]:
            stats["same number of statements"] += 1
        else:
            stats["MISMATCH"] += 1
            failures.append((case, block, theirs))
    print(f"== top-level splitting: {len(cases)} cases")
    for key, n in sorted(stats.items()):
        print(f"   {n:7d}  {key}")
    for case, block, theirs in failures[:verbose]:
        print(f"   case {case!r}\n     ours: {block!r}\n     M2 (statements, error): {theirs}")
    return len(failures)


def corpus_cases(dump, m2_src):
    """The text of every statement of a dump, with M2Core's tree for it."""
    files = {}
    for line in open(dump, encoding="utf-8"):
        rec = json.loads(line)
        path = rec["file"]
        if path not in files:
            data = open(os.path.join(m2_src, path), "rb").read()
            index, row, col = {}, 1, 0
            for off, byte in enumerate(data + b"\n"):
                index[(row, col)] = off
                if byte == 10:
                    row, col = row + 1, 0
                elif byte == 9:
                    col = (col + 8) // 8 * 8
                else:
                    col += 1
            index[(row, col)] = len(data) + 1
            files[path] = (data, index)
        data, index = files[path]
        start, stop = index[tuple(rec["start"])], index[tuple(rec["stop"])]
        text = data[start:stop].decode("utf-8", "surrogateescape")
        yield (f'{path}:{rec["start"][0]}', text, rec["tree"])


# --- comparison -------------------------------------------------------------

def expected_of_block(block):
    """From a --batch block: None if M2Core rejects, else the lowered form."""
    lines = block.split("\n")
    if any(l.startswith("error ") for l in lines):
        # M2 may stop at a binder error in an earlier statement
        return None if len(lines) == 1 else "multi"
    if len(lines) != 1 or lines[0].endswith(" ;"):
        return "multi"
    return convert(resolve(read_sexpr(lines[0])))


# Known differences of 1.25.11, the installed oracle, from 1.26.06: it has no
# `try … except`, `trap`, `finish` or `·=`, and its `~` is a postfix operator.
SKEW = re.compile(r"\b(except|trap|finish)\b|[·⊠⧢]=|(?<![\^_])~(?!=)")


def judge(src, exp, kind, text):
    """The outcome of one case, and what to show if it is a mismatch. A mismatch
    in a source using a feature that differs between the versions is only
    counted as such."""
    outcome, detail = judge_exactly(exp, kind, text)
    if detail and SKEW.search(src):
        return "differs, source uses a version-skewed feature", None
    return outcome, detail


def judge_exactly(exp, kind, text):
    if kind == "lost":
        return "lost", ("no answer from M2", "")
    if isinstance(exp, str) and exp == "multi":
        return "skipped: several statements", None
    if exp is None:
        if kind == "reject":
            return "both reject", None
        return "MISMATCH only M2Core rejects", ("only M2Core rejects", text)
    if kind == "reject":
        return "MISMATCH only M2 rejects", ("only M2 rejects", text)
    if kind == "bind":
        return "parsed, M2 binder error", None
    text = text.replace("(parallel-assign ( ", "(parallel-assign ")
    text = re.sub(r"\((global|local|thread) ([()])(?=[ )])", r"(\1 '\2", text)
    try:
        theirs = normalize(read_sexpr(text))
    except (AssertionError, IndexError):
        return "MISMATCH unreadable disassembly", (show(exp), text)
    if theirs and theirs[0] == "function" and matches(exp, theirs):
        return "same grouping", None
    return "MISMATCH grouping", (show(exp), show(theirs))


def compare(label, sources, expected, m2, work, verbose, names=None):
    names = names or sources
    results = run_m2(m2, work, sources)
    stats = collections.Counter()
    failures = []
    retried = 0
    for name, src, exp, result in zip(names, sources, expected, results):
        outcome, detail = judge(src, exp, *result)
        # earlier cases share the M2 process and can change its global state,
        # so a mismatch only counts if it also happens in a fresh one
        if detail and retried < 200:
            retried += 1
            again, detail2 = judge(src, exp, *run_m2(m2, work, [src])[0])
            if not detail2:
                outcome, detail = again + " (in a fresh M2)", None
        stats[outcome] += 1
        if detail:
            failures.append((name, *detail))
    print(f"== {label}: {len(sources)} cases")
    for key, n in sorted(stats.items()):
        print(f"   {n:7d}  {key}")
    for src, ours, theirs in failures[:verbose]:
        print(f"   case {src!r}\n     ours: {ours}\n     M2:   {theirs}")
    return len(failures)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sets", default="hand,pairs,fuzz,toplevel")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=10000)
    ap.add_argument("--parser", default=os.path.join(REPO, ".lake/build/bin/m2core-parse"))
    ap.add_argument("--m2", default="M2")
    ap.add_argument("--dump")
    ap.add_argument("--m2-src", default=os.path.join(REPO, "../M2/M2/Macaulay2"))
    ap.add_argument("--verbose", type=int, default=25)
    args = ap.parse_args()
    sys.setrecursionlimit(100000)
    work = os.path.abspath(os.path.join(REPO, ".lake", "m2core-diff"))
    os.makedirs(work, exist_ok=True)
    rng = random.Random(args.seed)
    load_synonyms(args.m2_src)
    failures = 0
    for name in args.sets.split(","):
        if name in ("corpus", "programs"):
            dump, root = args.dump, args.m2_src
            if name == "programs":
                dump, root = os.path.join(work, "programs.jsonl"), REPO
                folder = os.path.join("MacauleanTest", "M2Core", "programs", "m1")
                files = sorted(os.path.join(folder, f)
                               for f in os.listdir(os.path.join(REPO, folder))
                               if f.endswith(".m2"))
                subprocess.run([args.parser, "--dump", dump, *files], cwd=REPO, check=True)
            cases = [c for c in corpus_cases(dump, root)
                     # never hand M2 text that could touch the system if misread
                     if not re.search(r"\b(removeFile|removeDirectory|run|exec|fork|kill)\b", c[1])]
            sources = ["x -> (\n" + text + "\n)" for _, text, _ in cases]
            expected = [["function", convert(resolve(read_sexpr(tree)))] for _, _, tree in cases]
            names = [where + "  " + text[:100] for where, text, _ in cases]
            failures += compare(name + " statements", sources, expected, args.m2, work,
                                args.verbose, names)
            continue
        if name == "toplevel":
            failures += compare_toplevel(args.parser, args.m2, work,
                                         toplevel_cases(rng, args.count), args.verbose)
            continue
        if name == "hand":
            sets = [("hand", [wrap(c) for c in HAND])]
        elif name == "pairs":
            sets = [("operator pairs", [wrap(c) for c in pair_cases()])]
        else:
            sets = [("fuzz: token strings", [wrap(c) for c in soup_cases(rng, args.count)]),
                    ("fuzz: expressions",
                     [wrap(random_expr(rng, 4)) for _ in range(args.count)])]
        for label, sources in sets:
            expected = [expected_of_block(b) for b in run_ours(args.parser, work, sources)]
            failures += compare(label, sources, expected, args.m2, work, args.verbose)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
