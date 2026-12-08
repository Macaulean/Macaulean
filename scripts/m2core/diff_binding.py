#!/usr/bin/env python3
"""Compare M2Core's bound code with real Macaulay2's `disassemble`.

  diff_binding.py [--sets cases,errors,fuzz,core,tests] [--limit N] [--verbose]
                  [--m2-src DIR] [--seed N]

Sets:
  cases   hand-written scoping cases (below)
  errors  bind-time errors and warnings: messages and positions
  fuzz    the operator pairs and random sources of diff_grouping.py: what is
          accepted, and the code
  core    every top-level statement of m2/*.m2, wrapped as `() -> (...)`
  tests   every top-level statement of tests/normal/*.m2, wrapped the same way

Wrapping a statement in a function keeps it from running, and gives it a scope to
be local in.  `disassemble` shows frame slots and nesting depths; it prints a
global reference as a frame index, which is mapped back to a name by
disassembling `() -> name` in the same session.

The installed binary (1.25.11) is older than the pinned source (1.26.06).  Its
output format differs for `try`, parallel and augmented assignment; those forms
are translated.  Cases that use constructs it does not have are expected to be
rejected by it and are listed in KNOWN_SKEW.
"""
import argparse
import importlib.util
import json
import random
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
TOOL = ROOT / ".lake" / "build" / "bin" / "m2core-parse"
WORK = ROOT / ".lake" / "m2core-diff"

# Each case is a source unit whose last statement is a function.
CASES = [
    # parameters
    "x -> x", "(x) -> x", "(x,y) -> (x,y,z)", "() -> 1", "{x,y} -> x+y", "[a] -> a",
    "x -> x -> x", "x -> y -> z -> (x,y,z)", "(x,y) -> () -> (x,y)",
    # frames that exist only if they have slots
    "x -> () -> ((() -> x); z := 1)", "x -> () -> () -> x", "x -> () -> (y := 1; () -> (x,y))",
    "() -> () -> (a := 1; () -> () -> a)",
    # := and =
    "() -> (a := 1; a)", "() -> (a = 1; a)", "() -> (a := a; a)", "x -> (x := x+1; x)",
    "() -> (a := 1; a := 2; a)", "() -> (a := 1; () -> (a = 2; a))",
    "() -> (a := 1; () -> (a := 2; a))", "() -> (() -> (b := 1); b)",
    "() -> (if true then (c := 1) else (c := 2); c)",
    "() -> (while false do (d := 1); d)", "() -> (try (e := 1) else (f := 2); (e,f))",
    "() -> (new T from (g := 1); g)", "() -> ((h := 1) + h)", "() -> (i := j := 1; (i,j))",
    "() -> (k = 1; k := 2; k)",
    # for
    "() -> (for i from 0 to 3 do i)", "() -> (for i from 0 to 3 do (j := i); j)",
    "() -> (n := 3; for i from n to n+1 do (n := i; n); n)",
    "() -> (for i in {1,2} list i)", "() -> (for i when i < 3 list i do i)",
    "() -> (for i to 3 do for j to i do (i,j))", "() -> (x := 1; for i to x do () -> (i,x))",
    "() -> (for i to 3 do () -> () -> i)", "x -> (for x in x list x)",
    "() -> (for i to 3 list (for i to i list i))",
    # symbol quoting
    "() -> symbol x", "() -> (x := 1; symbol x)", "() -> (local x; x)", "() -> (local x; local x; x)",
    "() -> (x := 1; local x; x)", "() -> (global x; x)", "() -> (x := 1; global x)",
    "() -> (x := 1; () -> symbol x)", "() -> (x := 1; () -> (local x; x))",
    "() -> (symbol y; y := 2; symbol y)", "() -> (symbol +, symbol (*), symbol _, symbol for)",
    "() -> (x := 1; () -> global x)", "() -> (threadLocal zzthr; zzthr = 1; zzthr)",
    "() -> (symbol debugLevel, debugLevel, debugLevel = 1)",
    "() -> (symbol SPACE, symbol ;, symbol ,)",
    # . and .?
    "() -> (k := 1; T.k)", "() -> (k := 1; T.?k)", "() -> (k := 1; T.k = k)", "T -> T.x.y",
    # assignment targets
    "x -> (x#0 = 1)", "x -> (x#0 := 1)", "() -> (T + U := (a,b) -> a)", "() -> (- T := a -> a)",
    "() -> (T ! := a -> a)", "() -> (T_* := a -> a)", "() -> (T U := a -> a)", "() -> (T U = 1)",
    "() -> (M_(1,2) = 3)", "() -> (M_i := a -> a)", "() -> (x - y = 1)", "() -> (<< T := a -> a)",
    "() -> (not T := a -> a)", "() -> (T == U := (a,b) -> a)", "() -> (T ++ U = 1)",
    "() -> (new T := a -> a)", "() -> (new T of U := a -> a)", "() -> (new T from V := a -> a)",
    "() -> (new T of U from V := a -> a)", "() -> (T SPACE U := 1)",
    # augmented assignment
    "() -> (x := 1; x += 2)", "() -> (x += 2)", "x -> (x#0 += 1)", "x -> (x.a -= 1)",
    "x -> (x_0 *= 2; x |= x; x ||= x; x ??= x; x <<= 1; x >>= 1)",
    # parallel assignment
    "() -> ((a,b) = (1,2))", "() -> ((a,b) := (1,2); (a,b))", "() -> ({a,b} = (1,2))",
    "() -> ([a,b] := (1,2); a+b)", "() -> ((a) = 1)", "() -> ((a) := 1; a)",
    "(a,b) -> ((b,a) = (a,b))", "() -> ((a,b) := (b,a); () -> (a,b))",
    # sequences and brackets
    "() -> ()", "() -> (1;2;)", "() -> (;1)", "() -> (,1)", "() -> (1,)", "() -> (,)",
    "() -> (1,,2)", "() -> {}", "() -> {1}", "() -> []", "() -> <|1,2|>", "() -> ((1))",
    "() -> (((1,2)))", "() -> (1;2,3)", "() -> {1;2}",
    # control
    "x -> if x then 1", "x -> if x then 1 else 2", "x -> try x", "x -> try x else 2",
    "x -> try x then 1", "x -> try x then 1 else 2", "x -> catch x", "x -> while x do 1",
    "x -> while x list 1", "x -> while x list 1 do 2", "x -> (new x; new x of x; new x from x; new x of x from x)",
    "x -> (return; return x; break; break x; continue; step; throw x; time x; timing x; elapsedTime x; elapsedTiming x; shield x; TEST x; profile x; breakpoint x)",
    "x -> (-x; +x; not x; x!; x^*; x_*; x^~; x_~; x(*); x^!; x_!; <<x; ?x; <x; >x; <=x; >=x; |-x; ??x; <==x; <===x; *x; #x)",
    "x -> (x|x; x||x; x&x; x^^x; x..x; x..<x; x-x; x++x; x**x; x\\\\x; x*x; x/x; x\\x; x%x; x//x; x@x; x x; x@@x; x@@?x; x^x; x_x; x#x; x#?x; x<-x; x>>x; x=>x; x===>x; x<==>x; x==>x; x or x; x xor x; x and x; x===x; x==x; x=!=x; x!=x; x<x; x>x; x<=x; x>=x; x?x; x:x; x<<x; x|-x)",
    # literals
    '() -> ("a\\n\\"\\\\\\t\\x41\\101\\u00e9\\u20ac\\1z\\12\\0123", ///a"b\\c////d///)',
    '() -> ("\\u00e9\\ud83d\\ude00z\\ud83dq")',
    "() -> (0, 007, 12345678901234567890123456789, 0b101, 0o17, 0xfF, 0X1, 0B1)",
    "() -> (1.5, .5, 1e3, 1.25e-2, 2E2, 3p100, 1.5p30e2, 6.02e+23)",
    # file scope
    "y := 1; () -> y", "y := 1; () -> (y = 2)", "y := 1; () -> () -> y",
    "y := 1; x -> (x,y)", "y := 1; y := 2; () -> y", "y := 1; () -> symbol y",
    "y = 1; () -> y", "local w; () -> w", "(p,q) := (1,2); () -> (q,p)",
    "y := 1; () -> (for i to 1 do y)", "f := () -> f; () -> f",
]

# Cases the 1.25.11 binary rejects because the construct is newer.
KNOWN_SKEW = {
    "() -> (() = 1)": "`() =` is new in 1.26.06",
}

# `setupvar` in 1.25.11, `setupvarThread` in 1.26.06
NEW_THREAD_VARIABLES = {"currentFileDirectory", "currentFileName", "currentString",
                        "fileExitHooks"}

SKEW_PATTERNS = [
    (r"\bexcept\b", "except"), (r"\btrap\b", "trap"), (r"\bfinish\b", "finish"),
    (r"~(?![*])", "prefix/binary ~"), (r"\(\s*\)\s*:?=(?![=>])", "() ="),
    (r"[·⊠⧢]=", "augmented ·, ⊠, ⧢"),
    (r"\\u[dD][89abAB]", "surrogate pairs in strings"),
    (r"\blocal\s+[0-9\"]", "`local 1` is accepted by 1.25.11 (its parser does not return)"),
]


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, timeout=600, **kw)


def our_code(sources):
    """The disassembly of the last statement of each source, or an error line."""
    path = WORK / "batch"
    path.write_bytes(b"\0".join(sources))
    p = run([str(TOOL), "--code", "--batch", str(path)])
    if p.returncode != 0:
        sys.exit(f"m2core-parse failed: {p.stderr.decode(errors='replace')[:500]}")
    results, current = [], []
    for line in p.stdout.split(b"\n"):
        if line == b"%%":
            error = [l for l in current if re.match(rb"(lex|parse|bind|fuel) error ", l)]
            code = [l for l in current if l.startswith(b"(") or l[:1].isdigit() or l[:1] == b'"']
            if error:
                results.append("ERROR " + error[0].decode("latin-1"))
            else:
                last = code[-1].decode("latin-1")
                results.append(last[:-2] if last.endswith(" ;") else last)
            current = []
        else:
            current.append(line)
    return results


def m2_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def m2_code(sources, names, core):
    """Disassemble each source in one M2 session; also map global frame indices
    to names, for the names we expect."""
    files = []
    for i, src in enumerate(sources):
        f = WORK / f"s{i}.m2"
        f.write_bytes(src)
        files.append(f)
    script = [
        "zzOut = r -> (stdio << r << endl << flush);",
        'zzProbe = n -> zzOut("NAME " | n | " " | (try disassemble value("() -> " | n) else "?"));',
    ]
    for i, f in enumerate(files):
        script.append(f'zzOut "BEGIN {i}";')
        script.append(f"zzOut(try disassemble value get {m2_string(str(f))} else \"REJECTED\");")
        for n in sorted(names[i]):
            script.append(f"zzProbe {m2_string(n)};")
        script.append(f'zzOut "END {i}";')
    script.append("exit 0")
    path = WORK / "script.m2"
    path.write_text("\n".join(script) + "\n", encoding="latin-1")
    args = ["M2", "-q", "--no-readline", "--silent"]
    args += ["--no-preload"] if core else ["--no-core"]
    p = run(args + [str(path)], stdin=subprocess.DEVNULL)
    results = [None] * len(sources)
    maps = [dict() for _ in sources]
    current = None
    for line in p.stdout.decode("latin-1").split("\n"):
        if line.startswith("BEGIN "):
            current = int(line[6:])
        elif line.startswith("END "):
            current = None
        elif current is None:
            continue
        elif line.startswith("NAME "):
            _, name, rest = line.split(" ", 2)
            m = re.search(r"\((global|thread)-fetch (\d+)\)\)$", rest)
            if m:
                maps[current][(m.group(1), name)] = m.group(2)
        elif results[current] is None and (line == "REJECTED" or line.startswith("(")):
            results[current] = line
    for f in files:
        f.unlink()
    return results, maps


ATOM_AFTER = {"global", "thread", "global-fetch", "thread-fetch", "global-assign",
              "1-OP", "2-OP", "3-OP", "OP", "augmented-assign", "local"}


def parse_sexp(text):
    """Parse a disassembly into nested lists. Operator names may contain
    parentheses, so the word after certain heads is read as it stands."""
    i, n = 0, len(text)
    stack = [[]]
    while i < n:
        c = text[i]
        head = stack[-1][0] if len(stack[-1]) == 1 and len(stack) > 1 else None
        if c == " ":
            i += 1
        elif isinstance(head, str) and head in ATOM_AFTER:
            j = text.find(" ", i)
            j = n if j < 0 else j
            atom = text[i:j]
            if head in ("global", "thread", "global-fetch", "thread-fetch"):
                # followed directly by the closing parenthesis
                k = 3 if atom.startswith("(*)") else 1
                while k < len(atom) and atom[k] != ")":
                    k += 1
                atom = atom[:k]
                j = i + k
            stack[-1].append(("name", atom))
            i = j
        elif text.startswith("(*)", i):
            stack[-1].append("(*)")
            i += 3
        elif c == "(":
            stack.append([])
            i += 1
        elif c == ")":
            if len(stack) == 1:
                raise ValueError("unbalanced")
            x = stack.pop()
            stack[-1].append(x)
            i += 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            stack[-1].append(("string", text[i:j + 1]))
            i = j + 1
        else:
            j = i
            while j < n and text[j] not in " ()":
                j += 1
            stack[-1].append(text[i:j])
            i = j
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError("unbalanced")
    return stack[0][0]


def name_of(x):
    return x[1] if isinstance(x, tuple) else x


def drop_label(node, label):
    if label in node:
        k = node.index(label)
        return node[:k] + node[k + 2:]
    return node


def normalize_ours(x, index):
    """Rewrite our (1.26.06) forms into the 1.25.11 ones. A global reference
    becomes the frame index M2 gives that name, so that two names of one symbol
    (`coker`, `cokernel`) agree."""
    if not isinstance(x, list):
        return x
    x = [normalize_ours(y, index) for y in x]
    if not x:
        return x
    head = x[0]
    if head in ("thread-fetch", "global-fetch"):
        name = name_of(x[1])
        if name in NEW_THREAD_VARIABLES:
            head = "global-fetch"
        kind = head.split("-")[0]
        return [head, ("name", "#" + index[(kind, name)] if (kind, name) in index else name)]
    if head == "thread" and name_of(x[1]) in NEW_THREAD_VARIABLES:
        return ["global", x[1]]
    if head == "for":
        return drop_label(x, "framesize:")
    if head == "try":
        d = dict(zip(x[1::2], x[2::2]))
        return ["try", d["code:"], d["then:"], d["else:"]]
    if head == "parallel-assign":
        names = {("name", "#" + i): n for (_, n), i in index.items()}
        items = []
        for item in x[2]:
            if isinstance(item, list) and item[0] in ("global-fetch", "thread-fetch"):
                items.append("'" + names.get(item[1], name_of(item[1])))
            elif isinstance(item, list) and item[0] == "local-fetch":
                items.append([item[1], item[2]])
            else:
                items.append(item)
        return ["parallel-assign", items, x[3]]
    return x


def normalize_m2(x):
    if not isinstance(x, list):
        return x
    x = [normalize_m2(y) for y in x]
    if not x:
        return x
    head = x[0]
    if head == "function":
        return drop_label(x, "frameID:")
    if head in ("global-fetch", "thread-fetch"):
        return [head, ("name", "#" + name_of(x[1]))]
    if head == "augmented-assign":
        return x[:4]
    return x


def equal(ours, theirs):
    if isinstance(ours, list) and ours[:1] == ["real"]:
        if not isinstance(theirs, str):
            return False
        value = Fraction(int(ours[1])) * Fraction(10) ** int(ours[2])
        try:
            other = float(theirs)
        except ValueError:
            return False
        return abs(float(value) - other) <= 1e-5 * abs(float(value))
    if isinstance(ours, list):
        return (isinstance(theirs, list) and len(ours) == len(theirs)
                and all(equal(a, b) for a, b in zip(ours, theirs)))
    return name_of(ours) == name_of(theirs)


def show(x):
    if isinstance(x, list):
        return "(" + " ".join(show(y) for y in x) + ")"
    return str(name_of(x))


def first_difference(a, b):
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and a[:1] != ["real"]:
        for x, y in zip(a, b):
            if not equal(x, y):
                return first_difference(x, y)
    return f"ours {show(a)[:200]}\n      M2   {show(b)[:200]}"


ERROR_CASES = [
    "1 = 2", '"a" = 2', "1.5 := 2", "a.1 = 2", "a.1", "a.?1", 'a."b"', "a.(b)", "a.b.1",
    "(x,x) -> 1", "(x,y,x) -> 1", "(1,x) -> 1", "(x,1) -> 1", "((x)) -> 1", "(x;y) -> 1",
    "(,x) -> 1", "1 -> 1", '"x" -> 1', "(x+y) -> 1", "x y -> 1", "(x,y+1) -> 1",
    "for 1 to 3 do 1", "for (i) to 3 do 1", "for i+1 to 3 do 1",
    "x.y := 2", "x#0 := 2", "x.?y = 1", "x === y = 1", "x < y := 1", "x => y = 1",
    "x -> y = 1", "if a then b = 1", "(if a then b) = 1", "new T = 1", "symbol x = 1",
    "local x := 1", "x or y := 1", "- x - = 1",
    "(1,2) = 3", "(a,1) := 3", '(a,"s") = 3', "(1) = 3", "{a,2} = 3",
    "threadLocal print", "x => 1 := 2", "# x := 1", "# x = 1",
    "a.1 + (x,x) -> 1", "(1 = 2; 3 = 4)", "((x,x) -> 1) + (y.2)",
    # warnings
    "x := 1; x := 2", "f = () -> (y := 1; y := 2)", "(a,b) -> (a := b)",
    "z := 1; f = () -> (z := 2)", "(u := 1; u := 2; 1 = 2)",
    # no error and no warning
    "new T of U from x -> x", "global x = 1", "x; threadLocal x",
    "x#0 = 1", "x.y = 2", "x_0 = 1", "T + U := f", "- T := f", "T ! = 1", "(a) = 1",
]


def messages_ours(path):
    p = run([str(TOOL), "--code", str(path)])
    out = []
    for line in p.stdout.decode("utf-8", errors="replace").split("\n"):
        m = re.match(r"\s*(?:(?:bind|parse|lex) error|(warning)) (\d+):(\d+): (.*)", line)
        if m:
            out.append(("warning" if m.group(1) else "error", int(m.group(2)),
                        int(m.group(3)), m.group(4)))
    return sorted(out)


M2_MESSAGE = re.compile(
    r"/err\d+\.m2:(\d+):(\d+):\([^)]*\):(?:\[\d+\]:)? (error|warning): (.*)")


# what `d/binding.d` and the parser say; anything else M2 prints comes from
# evaluation, which we do not do
FRONT_END_MESSAGES = re.compile(
    r"^(expected (a symbol|symbol$|parenthesized|single identifier)|syntax error|"
    r"duplicate symbol|can't assign|left hand side|undefined symbol|flagged symbol|"
    r"symbol already present|local declaration of)")


def m2_messages(path):
    """Run one case in its own M2 (`try` would swallow the messages)."""
    p = run(["M2", "--no-core", "-q", "--no-readline", "--silent", "--stop", str(path), "-e", "exit 0"],
            stdin=subprocess.DEVNULL)
    out = []
    for line in (p.stderr + p.stdout).decode("utf-8", errors="replace").split("\n"):
        m = M2_MESSAGE.search(line)
        if m and FRONT_END_MESSAGES.match(m.group(4)):
            out.append((m.group(3), int(m.group(1)), int(m.group(2)), m.group(4)))
    return sorted(set(out))


def unfiltered_messages(m2_src):
    """The messages of `d/binding.d` that `FRONT_END_MESSAGES` would drop."""
    code = "\n".join(line for line in (m2_src / "d" / "binding.d").read_text().split("\n")
                     if not line.strip().startswith("--"))
    call = r'(?:makeErrorTree|printErrorMessage|printWarningMessage)\(\s*[^,()]+,\s*"([^"]*)"'
    return sorted({m for m in re.findall(call, code) if not FRONT_END_MESSAGES.match(m)})


def compare_errors(verbose):
    """Compare the error and warning messages and their positions."""
    counts = {"same": 0, "different": 0, "skew": 0}
    report = []
    deltas = set()
    for i, case in enumerate(ERROR_CASES):
        f = WORK / f"err{i}.m2"
        f.write_text(case + "\n")
        ours = messages_ours(f)
        m2 = m2_messages(f)
        same = [(k, l, msg) for k, l, _, msg in ours] == [(k, l, msg) for k, l, _, msg in m2]
        if same:
            deltas |= {b[2] - a[2] for a, b in zip(ours, m2)}
        if same:
            counts["same"] += 1
        else:
            kind = "skew" if case in ERROR_SKEW else "different"
            counts[kind] += 1
            if kind == "different" or verbose:
                report.append(f"  [{kind}] {case!r}\n      ours {ours}\n      M2   {m2}")
        f.unlink()
    # M2 and ours must count columns the same way
    if len(deltas) > 1:
        counts["different"] += 1
        report.append(f"  column offsets between M2 and ours are not constant: {sorted(deltas)}")
    elif deltas:
        report.append(f"  (M2 column = ours + {deltas.pop()})")
    return counts, report


ERROR_SKEW = {"(if a then b) = 1"}   # parallel assignment of non-symbols


def fuzz_items(seed, count=10000):
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location(
        "diff_grouping", Path(__file__).with_name("diff_grouping.py"))
    g = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(g)
    rng = random.Random(seed)
    sources = g.pair_cases() + g.soup_cases(rng, count)
    sources += [g.random_expr(rng, 4) for _ in range(count)]
    items = [(s, g.wrap(s).encode()) for s in sources]
    # drop sources that split into several statements: `value` would run them
    path = WORK / "batch"
    path.write_bytes(b"\0".join(src for _, src in items))
    out = run([str(TOOL), "--batch", str(path)]).stdout.decode("utf-8", "replace")
    blocks = out.split("%%\n")[:-1]
    return [item for item, block in zip(items, blocks)
            if sum(not line.startswith("error ") for line in block.splitlines()) <= 1]


def byte_offsets(data):
    """(line, column) to byte offset, with the lexer's column rule."""
    table = {}
    line, col = 1, 0
    for i, b in enumerate(data):
        table[(line, col)] = i
        if b == 10:
            line, col = line + 1, 0
        elif b == 9:
            col = (col + 8) // 8 * 8
        else:
            col += 1
    table[(line, col)] = len(data)
    return table


def statements(files, preCore):
    """The source text of every top-level statement of the files."""
    out = WORK / "dump"
    args = [str(TOOL), "--dump", str(out)] + (["--pre-core"] if preCore else [])
    p = run(args + [str(f) for f in files])
    if p.returncode != 0:
        sys.exit("m2core-parse --dump failed")
    cache = {}
    result = []
    for line in out.read_text().splitlines():
        row = json.loads(line)
        path = row["file"]
        if path not in cache:
            data = Path(path).read_bytes()
            cache[path] = (data, byte_offsets(data))
        data, table = cache[path]
        start = table[tuple(row["start"])]
        stop = table[tuple(row["stop"])]
        label = f"{Path(path).name}:{row['start'][0]}"
        result.append((label, b"() -> (\n" + data[start:stop] + b"\n)"))
    return result


NAME_RE = re.compile(r"\((?:global|thread)-fetch ([^ )]+)\)")


def other_parallel_target(x):
    """Whether the code assigns in parallel to something that is not a
    variable, which 1.25.11 rejects."""
    if not isinstance(x, list):
        return False
    if x[:1] == ["parallel-assign"] and any(
            not (isinstance(i, list) and i[0] in ("global-fetch", "local-fetch", "thread-fetch"))
            for i in x[2]):
        return True
    return any(other_parallel_target(y) for y in x)


def compare(items, core, verbose, batch=400):
    counts = {"same": 0, "different": 0, "skew": 0, "both reject": 0, "only M2 rejects": 0,
              "only we reject": 0}
    report = []
    reasons = {}
    for start in range(0, len(items), batch):
        chunk = items[start:start + batch]
        sources = [s for _, s in chunk]
        ours = our_code(sources)
        names = [set(NAME_RE.findall(o)) for o in ours]
        theirs, maps = m2_code(sources, names, core)
        for (label, src), o, t, m in zip(chunk, ours, theirs, maps):
            text = src.decode("utf-8", errors="replace")
            skew = [why for pat, why in SKEW_PATTERNS if re.search(pat, text)]
            if t is None:
                kind, detail = "only M2 rejects", "no output from M2"
            elif t == "REJECTED" and o.startswith("ERROR"):
                kind, detail = "both reject", o
            elif t == "REJECTED":
                kind, detail = "only M2 rejects", ""
                try:
                    if other_parallel_target(parse_sexp(o)):
                        skew.append("parallel assignment of non-symbols")
                except ValueError:
                    pass
            elif o.startswith("ERROR"):
                kind, detail = "only we reject", o
            else:
                try:
                    a = normalize_ours(parse_sexp(o), m)
                    b = normalize_m2(parse_sexp(t))
                    if equal(a, b):
                        kind, detail = "same", ""
                    else:
                        kind, detail = "different", first_difference(a, b)
                except (ValueError, KeyError, IndexError) as e:
                    kind, detail = "different", f"cannot read: {e}: {o[:150]} / {t[:150]}"
            if kind != "same" and (skew or label in KNOWN_SKEW):
                detail = ", ".join(skew) or KNOWN_SKEW[label]
                reasons[detail] = reasons.get(detail, 0) + 1
                kind = "skew"
            counts[kind] += 1
            if kind != "same" and (kind not in ("skew", "both reject") or verbose):
                report.append(f"  [{kind}] {label}\n      {detail}")
    if verbose:
        report = [f"  skew: {n} x {why}" for why, n in sorted(reasons.items())] + report
    return counts, report


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sets", default="cases,errors,fuzz,core,tests")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--m2-src", default=str(ROOT.parent / "M2" / "M2" / "Macaulay2"))
    args = ap.parse_args()
    if not TOOL.exists():
        sys.exit("run `lake build m2core-parse` first")
    WORK.mkdir(parents=True, exist_ok=True)
    src = Path(args.m2_src)
    print("M2", run(["M2", "--version"]).stdout.decode().strip())
    failed = False
    for name in args.sets.split(","):
        if name == "errors":
            if missing := unfiltered_messages(src):
                sys.exit(f"FRONT_END_MESSAGES does not cover {missing}")
            counts, report = compare_errors(args.verbose)
            print(f"errors: {len(ERROR_CASES)} sources: "
                  + ", ".join(f"{v} {k}" for k, v in counts.items() if v))
            for line in report:
                print(line)
            failed = failed or counts["different"] > 0
            continue
        if name == "fuzz":
            items = fuzz_items(args.seed)
            core = True
        elif name == "cases":
            items = [(c, c.encode()) for c in CASES + [k for k in KNOWN_SKEW if "->" in k]]
            core = False
        elif name == "core":
            items = statements(sorted((src / "m2").glob("*.m2")), True)
            core = False
        elif name == "tests":
            items = statements(sorted((src / "tests" / "normal").glob("*.m2")), False)
            core = True
        else:
            sys.exit(f"unknown set {name}")
        if args.limit:
            items = items[:args.limit]
        counts, report = compare(items, core, args.verbose)
        print(f"{name}: {len(items)} sources: " + ", ".join(f"{v} {k}" for k, v in counts.items() if v))
        for line in report[:60]:
            print(line)
        if len(report) > 60:
            print(f"  ... {len(report) - 60} more")
        failed = failed or counts["different"] > 0 or counts["only we reject"] > 0
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
