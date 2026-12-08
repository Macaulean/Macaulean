#!/usr/bin/env python3
"""Generate Macaulean/M2Core/BootNames.lean: the global dictionary that the D
layer has built when startup.m2 begins to run.

  gen_boot.py <M2>/M2/Macaulay2 [--check] [--nocore-extra]

Sources:
  * docs/m2core/builtins.json and engine-interface.json (the setup* registrations,
    including the raw functions)
  * d/binding.d (keywords and operators)
  * d/*.d, d/*.dd (symbols made by makeProtectedSymbolClosure, which have no value)

--check also compares the result with the recorded `M2 --no-core` namespace and
prints what differs. The names that only startup.m2 defines are not included: the
evaluator creates them by running startup.m2.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
DOCS = ROOT / "docs" / "m2core"
OUT = ROOT / "Macaulean" / "M2Core" / "BootNames.lean"


def strip_comments(text):
    """Remove D comments (-- to end of line, -* *-), keeping string literals."""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif c == "'" and i + 2 < n and (text[i + 2] == "'" or (text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'")):
            j = i + (3 if text[i + 2] == "'" else 4)
            out.append(text[i:j])
            i = j
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif text.startswith("-*", i):
            j = text.find("*-", i + 2)
            i = n if j < 0 else j + 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def d_string(lit):
    return lit.replace('\\\\', '\\').replace('\\"', '"')


def keywords(binding):
    """The words d/binding.d turns into keyword symbols."""
    start = binding.index("bumpPrecedence();\n     wordEOF")
    end = binding.index("export GlobalAssignS")
    body = strip_comments(binding[start:end])
    names = []
    single = ("unaryword|postfix|unarybinaryleft|unarybinaryright|binaryleft|nright|nleftword"
              "|nunarybinaryleft|token|binaryright|binaryrightword|special")
    for m in re.finditer(r'\b(?:%s)\(\s*"((?:\\.|[^"\\])*)"' % single, body):
        names.append(d_string(m.group(1)))
    for m in re.finditer(r'\bparens\(\s*"((?:\\.|[^"\\])*)"\s*,\s*"((?:\\.|[^"\\])*)"', body):
        names += [d_string(m.group(1)), d_string(m.group(2))]
    # `NewlineW` is never given to makeKeyword
    names = [x for x in names if x != "-*newline*-"]

    binary = re.search(r"export opsWithBinaryMethod := array\(SymbolClosure\)\((.*?)\);",
                       strip_comments(binding), re.S).group(1)
    binary = [x.strip() for x in binary.split(",") if x.strip()]
    skip = re.search(r"while \((.*?)\)\s*do offset", binding, re.S).group(1)
    skip = set(re.findall(r"=== (\w+)", skip))
    var_name = {}
    stripped = strip_comments(binding)
    for m in re.finditer(r'export (\w+)\s*:=\s*(?:makeKeyword\()?\w+\(\s*"((?:\\.|[^"\\])*)"', stripped):
        var_name[m.group(1)] = d_string(m.group(2))
    var_name.setdefault("SharpS", "#")
    augmented = [var_name[v] + "=" for v in binary if v not in skip]
    return names + augmented


def collect(m2):
    entries = {}  # name -> (kind, protected, thread)
    notes = []

    def add(name, kind, protected, thread=False):
        if name in entries:
            notes.append(f"registered twice: {name} ({entries[name][0]}, {kind})")
        entries[name] = (kind, protected, thread)

    for name in keywords((m2 / "d" / "binding.d").read_text()):
        add(name, "keyword", True)
    for path in sorted((m2 / "d").glob("*.d")) + sorted((m2 / "d").glob("*.dd")):
        text = strip_comments(path.read_text(errors="replace"))
        for m in re.finditer(r'\bmakeProtectedSymbolClosure\("((?:\\.|[^"\\])*)"\)', text):
            add(d_string(m.group(1)), "symbol", True)

    builtins = json.loads((DOCS / "builtins.json").read_text())["builtins"]
    builtins += json.loads((DOCS / "engine-interface.json").read_text())["raw_functions"]
    kinds = {"setupfun": "function", "setupconst": "constant",
             "setupvar": "variable", "setupvarThread": "threadVariable"}
    for b in builtins:
        if b["kind"] not in kinds or b["named_by_symbol"]:
            continue
        protected = b["kind"] in ("setupfun", "setupconst") and not b["unprotected"]
        add(b["name"], kinds[b["kind"]], protected, b["kind"] == "setupvarThread")
    return entries, notes


def name_key(name):
    k = 0
    for c in name:
        k = k * 0x200000 + ord(c) + 1
    return k


def lean_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


KINDS = {"keyword": ".keyword", "function": ".function", "constant": ".constant",
         "variable": ".variable", "threadVariable": ".threadVariable", "symbol": ".symbol"}


def render(entries):
    rows = sorted(entries.items(), key=lambda kv: name_key(kv[0]))
    lines = [
        "/-! Generated by `scripts/m2core/gen_boot.py`. Do not edit. -/",
        "",
        "namespace M2Core",
        "",
        "/-- How `d/` creates a built-in global symbol. -/",
        "inductive BootKind where",
        "  | keyword | function | constant | variable | threadVariable | symbol",
        "  deriving Repr, BEq, DecidableEq, Inhabited",
        "",
        "/-- A built-in symbol; `key` is `nameKey name`, precomputed for the kernel. -/",
        "structure BootEntry where",
        "  key : Nat",
        "  name : String",
        "  kind : BootKind",
        "  isProtected : Bool",
        "  deriving Repr, Inhabited",
        "",
        f"def bootEntryCount : Nat := {len(rows)}",
        "",
    ]
    chunk = 100
    parts = []
    for i in range(0, len(rows), chunk):
        part = f"bootEntries{i // chunk}"
        parts.append(part)
        body = ",\n".join(
            f"  ⟨{name_key(n)}, {lean_string(n)}, {KINDS[k]}, {'true' if p else 'false'}⟩"
            for n, (k, p, _) in rows[i:i + chunk])
        lines += [f"private def {part} : List BootEntry := [", body + "]", ""]
    lines += ["/-- In increasing `key` order; a symbol's id is its position. -/",
              "def bootEntries : List BootEntry :=",
              "  " + " ++ ".join(parts), "", "end M2Core", ""]
    return "\n".join(lines)


def check(entries):
    """Compare with the `M2 --no-core` namespace of the installed binary."""
    tsv = sorted((DOCS / "data").glob("nocore-globals-*.tsv"))[-1]
    ns = json.loads((DOCS / "builtins.json").read_text())["namespace_check"]
    startup = set(ns["binary_only_defined_in_startup_m2"])
    binary = {}
    for line in tsv.read_text().splitlines():
        parts = line.split("\t")
        binary[parts[0]] = (parts[1], len(parts) > 2 and parts[2] == "protected")
    missing = sorted(set(binary) - set(entries))
    extra = sorted(set(entries) - set(binary))
    differ = sorted(n for n in set(entries) & set(binary)
                    if entries[n][1] != binary[n][1])
    print(f"boot: {len(entries)}, binary no-core: {len(binary)}")
    print(f"in the binary only, defined by startup.m2 ({len([x for x in missing if x in startup])}):")
    print("  " + " ".join(x for x in missing if x in startup))
    print(f"in the binary only, other ({len([x for x in missing if x not in startup])}):")
    print("  " + " ".join(x for x in missing if x not in startup))
    print(f"in the source only ({len(extra)}):")
    print("  " + " ".join(extra))
    print(f"protection differs ({len(differ)}):")
    for n in differ:
        print(f"  {n}: source {entries[n][1]} ({entries[n][0]}), binary {binary[n][1]}")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if len(args) != 1:
        sys.exit(__doc__)
    entries, notes = collect(Path(args[0]))
    OUT.write_text(render(entries))
    print(f"wrote {OUT.relative_to(ROOT)}: {len(entries)} symbols")
    for n in notes:
        print(n)
    if "--check" in sys.argv:
        check(entries)


if __name__ == "__main__":
    main()
