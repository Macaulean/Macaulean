#!/usr/bin/env python3
"""Scrape the Macaulay2 D-language interpreter sources for the M2Core prep catalogs.

The script reads the D layer (M2/Macaulay2/d) and does not change it. From it, it builds:

  * engine-interface.json : every raw* builtin, the D-level operators on Raw types,
                            and the Raw classes. This is the interpreter/engine boundary.
  * builtins.json         : every other setupfun/setupconst/setupvar/setupop/setup
                            name, with effect flags and "typical value" signatures.
  * engine-interface-table.md : a generated per-function table, linked from the
                            hand-written engine-interface.md.

All extraction is heuristic, based on regular expressions over D source. Each JSON
entry records its source file:line, so any field can be checked against the source.

Usage:
  scrape_d.py --m2 <path to M2 repo>/M2/Macaulay2 --out <docs/m2core>
              [--trace <startup-builtin-calls.tsv>]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

# ---------------------------------------------------------------------------
# Tier T2: the first mathematical slice. That slice is QQ / ZZ / ZZ/p,
# polynomial rings with monomial orders, element arithmetic, matrices,
# Groebner bases, factorization and gcd. This set is curated by hand; the
# raw* calls inside the m2 code paths for these operations are added
# automatically (see `slice_seed_files`).
T2_CURATED = {
    # coefficient rings
    "rawZZ", "rawQQ", "rawZZp", "rawARingZZp", "rawARingZZpFlint", "rawARingZZFlint",
    "rawARingQQFlint", "rawARingGaloisField", "rawCharacteristic",
    # monoids and orders
    "rawMonomialOrdering", "rawProductMonomialOrdering", "rawMonoid", "rawMakeMonomial",
    "rawSparseListFormMonomial", "rawNumberOfVariables", "rawNumberOfInvertibleVariables",
    # rings
    "rawPolynomialRing", "rawQuotientRing", "rawFraction", "rawRing", "rawAmbientRing",
    "rawDenominatorRing", "rawIsField", "rawDeclareField", "rawRingVar", "rawFromNumber",
    "rawToInteger", "rawToRational",
    # elements
    "rawGetTerms", "rawPairs", "rawTerm", "rawLeadCoefficient", "rawLeadMonomial",
    "rawLeadTerm", "rawMultiDegree", "rawDegree", "rawIsZero", "rawIsHomogeneous",
    "rawHomogenize", "rawNumerator", "rawDenominator", "rawCoefficient", "rawPromote",
    "rawLift", "rawDivMod", "rawPower", "rawIsDense", "rawGetPart", "rawGetParts",
    "rawTermCount", "rawMonomialOrderingContainsRing",
    # free modules and matrices
    "rawFreeModule", "rawRank", "rawMultiDegree", "rawMatrix1", "rawMatrix2",
    "rawSparseMatrix1", "rawSparseMatrix2", "rawMatrixEntry", "rawIdentity", "rawZero",
    "rawSource", "rawTarget", "rawNumberOfRows", "rawNumberOfColumns", "rawConcat",
    "rawDirectSum", "rawSubmatrix", "rawDual", "rawReshape", "rawFlip", "rawTensor",
    "rawMatrixRemake1", "rawMatrixRemake2", "rawGetMatrixEntry", "rawSortColumns",
    "rawCoefficients", "rawMonomials", "rawInitial", "rawIsZeroMatrix",
    # ring maps
    "rawRingMap", "rawRingMapEval",
    # Groebner bases
    "rawGB", "rawGBSetStop", "rawStartComputation", "rawStatus1", "rawStatus2",
    "rawGBGetMatrix", "rawGBGetLeadTerms", "rawGBChangeOfBasis", "rawGBSyzygies",
    "rawGBMinimalGenerators", "rawGBMatrixRemainder", "rawGBMatrixLift", "rawGBContains",
    "rawGBForce", "rawMarkedGB",
    # gcd and factoring
    "rawGCD", "rawExtendedGCD", "rawFactor", "rawZZfactor", "rawCharSeries",
}

# Effect classes for non-raw builtins (Prep 2 uses these). Names are matched exactly.
EFFECTS = {
    "fs-read": {
        "get", "fileExists", "fileReadable", "fileWritable", "fileExecutable", "fileTime",
        "fileLength", "fileMode", "isDirectory", "isRegularFile", "readDirectory",
        "readlink", "realpath", "openIn", "read", "getc", "atEndOfFile", "isReady",
        "simpleLoad", "simpleInput", "openDatabase", "currentDirectory",
    },
    "fs-write": {
        "openOut", "openOutAppend", "openInOut", "openDatabaseOut", "mkdir",
        "removeDirectory", "removeFile", "linkFile", "symlinkFile", "changeDirectory",
        "moveFile", "setFileTime", "fileMode",
    },
    "env": {"getenv", "setenv", "environment", "commandLine", "homeDirectory", "getpid"},
    "clock": {"currentTime", "cpuTime", "fileTime", "elapsedTime", "timing", "elapsedTiming",
              "time", "nanosleep", "sleep"},
    "process": {"run", "exec", "fork", "wait", "kill", "exit", "dlopen", "runSimpleString",
                "openListener", "isListener", "getpid"},
    "threads": {"schedule", "taskResult", "isReady", "cancelTask", "isCanceled",
                "threadTest", "setIOThreadMode", "getIOThreadMode", "allowableThreads"},
    "random": {"random", "setRandomSeed", "rawRandomInitialize", "rawSetRandomSeed",
               "rawSetRandomMax", "rawRandomZZ", "rawRandomQQ"},
}
EXTERNAL_PREFIXES = {
    "python": ("python",),
    "mysql": ("mysql",),
    "xml": ("xml",),
    "ffi": ("ffi",),
}

# ---------------------------------------------------------------------------

SETUP_START_RE = re.compile(r'\b(?P<kind>setupfun|setupconst|setupvarThread|setupvar|setupop|setup)\s*\(')
UNPROTECT_RE = re.compile(r'\s*\.\s*Protected\s*=\s*false')


def balanced_args(text: str, open_pos: int):
    """Given the index of '(' return (inner_text, index_after_closing_paren)."""
    depth, i, in_str = 0, open_pos, False
    while i < len(text):
        c = text[i]
        if in_str:
            if c == "\\":
                i += 1
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                return text[open_pos + 1:i], i + 1
        i += 1
    return None, None


def split_top_commas(s: str) -> list[str]:
    parts, depth, cur, in_str = [], 0, "", False
    for c in s:
        if in_str:
            cur += c
            if c == '"':
                in_str = False
            continue
        if c == '"':
            in_str = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        if c == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += c
    parts.append(cur.strip())
    return parts


def find_registrations(fname: str, text: str):
    for m in SETUP_START_RE.finditer(text):
        line_start = text.rfind("\n", 0, m.start()) + 1
        if "--" in text[line_start:m.start()]:
            continue  # commented out
        if text[line_start:m.start()].rstrip().endswith(("export", ":")) and \
                re.search(r'(export\s+)?setup\w*\s*\([^)]*:', text[m.start():m.start() + 80]):
            continue  # the definition of setupfun itself (common.d)
        inner, after = balanced_args(text, m.end() - 1)
        if inner is None:
            continue
        args = split_top_commas(inner)
        if len(args) < 2:
            continue
        first = args[0]
        if first.startswith('"'):
            name, by_sym = first.strip('"'), False
        elif re.fullmatch(r'\w+', first):
            name, by_sym = first, True
        else:
            continue
        unprotected = bool(UNPROTECT_RE.match(text, after))
        yield {
            "kind": m.group("kind"),
            "name": name,
            "named_by_symbol": by_sym,
            "target": ", ".join(args[1:]),
            "unprotected": unprotected,
            "file": fname,
            "line": line_of(text, m.start()),
        }
TYPICAL_RE = re.compile(r'--\s*#\s*typical value:\s*(?:symbol\s+)?(.+?)\s*$', re.M)
CCODE_RE = re.compile(r'Ccode\(\s*([\w.]+)\s*,\s*"\s*([A-Za-z_][\w:<>]*)\s*\(')
IS_RE = re.compile(r'\bis\s+(?:\w+\s*:\s*)?(\w+(?:Cell)?)\s+do\b')
WRONG_RE = re.compile(r'\b(WrongArg\w*|WrongNumArgs)\(\s*([^()]*?)\s*\)')
LENGTH_RE = re.compile(r'length\(\s*\w+\s*\)\s*(==|!=|<=|>=|<|>)\s*(\d+)')
OP_DEF_RE = re.compile(
    r'^export\s+(?:\((?P<x>\w+):(?P<tx>\w+)\)\s*)?(?P<op>[-+*/^%<>=!]+|//)\s*'
    r'\((?P<y>\w+):(?P<ty>\w+)\)\s*:\s*(?P<ret>\w+)', re.M)
HEADER_CONNECTED_RE = re.compile(r'(\w+)\s*\([^;{]*\)\s*;[^\n]*connected[^\n]*', re.M)


def line_of(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def load_d_sources(ddir: Path) -> dict[str, str]:
    files = sorted(list(ddir.glob("*.d")) + list(ddir.glob("*.dd")))
    return {f.name: f.read_text(errors="replace") for f in files}


def find_definition(srcs: dict[str, str], prefer: str, ident: str):
    """Locate `ident(e:Expr):Expr := ...` and return (file, line, body_text)."""
    pat = re.compile(
        r'^(?:export\s+)?' + re.escape(ident) + r'\s*\(\s*\w+\s*:\s*Expr\s*\)\s*:\s*Expr\s*:=',
        re.M)
    order = [prefer] + [f for f in srcs if f != prefer]
    for fname in order:
        text = srcs[fname]
        m = pat.search(text)
        if not m:
            continue
        start = m.start()
        # The body ends at the next top-level definition or setup line.
        end_pat = re.compile(r'^(?:export\s|setup\w*\(|[A-Za-z_]\w*\s*(?:\(|:=))', re.M)
        nxt = end_pat.search(text, m.end())
        end = nxt.start() if nxt else len(text)
        return fname, line_of(text, start), text[start:end]
    return None, None, ""


def analyse_body(body: str) -> dict:
    cfuncs, rettypes = [], []
    for rt, fn in CCODE_RE.findall(body):
        if fn not in cfuncs:
            cfuncs.append(fn)
        rettypes.append(rt)
    arg_types = []
    for t in IS_RE.findall(body):
        if t not in arg_types:
            arg_types.append(t)
    wrong = []
    for k, a in WRONG_RE.findall(body):
        s = f"{k}({a})"
        if s not in wrong:
            wrong.append(s)
    arities = sorted({int(n) for op, n in LENGTH_RE.findall(body) if op == "=="})
    for k, a in WRONG_RE.findall(body):
        if k == "WrongNumArgs":
            for n in re.findall(r'\d+', a):
                arities = sorted(set(arities) | {int(n)})
    may_fail = any(rt.endswith("OrNull") for rt in rettypes) or "engineErrorMessage" in body
    raw_results = sorted({rt.removesuffix("OrNull") for rt in rettypes if rt.startswith("Raw")})
    return {
        "c_functions": cfuncs,
        "c_return_types": sorted(set(rettypes)),
        "raw_results": raw_results,
        "arg_patterns": arg_types,
        "arg_errors": wrong,
        "arities": arities,
        "may_fail": may_fail,
    }


def scan_m2_refs(m2dir: Path, pkgdir: Path, names: set[str]):
    """Count references to each name in Core (m2/*.m2, startup.m2.in) and in packages."""
    word = re.compile(r"[A-Za-z][A-Za-z0-9']*")
    core: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    pkgs: dict[str, int] = defaultdict(int)
    core_files = sorted(m2dir.glob("*.m2")) + [m2dir / "startup.m2.in"]
    for f in core_files:
        if not f.exists():
            continue
        for line in f.read_text(errors="replace").splitlines():
            code = line.split("--", 1)[0]
            for w in word.findall(code):
                if w in names:
                    core[w][f.name] += 1
    if pkgdir.exists():
        for f in pkgdir.rglob("*.m2"):
            try:
                text = f.read_text(errors="replace")
            except OSError:
                continue
            for w in set(word.findall(text)):
                if w in names:
                    pkgs[w] += 1
    return core, pkgs


def header_connections(edir: Path):
    """Map C function -> (header:line, declaration) from e/interface/*.h, plus the
    raw name given in its `connected: rawX` comment, if any."""
    decl = {}
    for h in sorted((edir / "interface").glob("*.h")):
        text = h.read_text(errors="replace")
        for m in re.finditer(r'^[^\n#/]*?\b(\w+)\s*\(([^;{}]*)\)\s*;([^\n]*)', text, re.M):
            fn = m.group(1)
            if fn in ("if", "while", "return", "sizeof"):
                continue
            comment = m.group(3)
            conn = re.search(r'connected:?\s*(raw\w+)', comment)
            decl.setdefault(fn, {
                "header": f"e/interface/{h.name}:{line_of(text, m.start())}",
                "declaration": " ".join(m.group(0).split())[:240],
                "connected_to": conn.group(1) if conn else None,
            })
    return decl


def load_trace(path: Path | None):
    if not path:
        return None
    calls = {}
    for line in path.read_text().splitlines():
        if "\t" in line:
            k, v = line.split("\t", 1)
            try:
                calls[k] = int(v)
            except ValueError:
                pass
    return calls


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--m2", required=True, type=Path, help="path to M2/Macaulay2")
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--trace", type=Path, help="TSV name<TAB>count from trace_startup.sh")
    ap.add_argument("--trace-excluded", type=Path,
                    help="comma-separated names the trace could not wrap")
    ap.add_argument("--globals", type=Path,
                    help="TSV name<TAB>class<TAB>protected from dump_globals.m2")
    ap.add_argument("--binary-version", default=None,
                    help="version of the M2 binary that produced --trace/--globals")
    args = ap.parse_args()

    ddir, m2dir, edir = args.m2 / "d", args.m2 / "m2", args.m2 / "e"
    pkgdir = args.m2 / "packages"
    srcs = load_d_sources(ddir)
    trace = load_trace(args.trace)
    trace_excl = set()
    if args.trace_excluded and args.trace_excluded.exists():
        trace_excl = {x for x in args.trace_excluded.read_text().strip().split(",") if x}
    binary_globals: dict[str, tuple[str, bool]] = {}
    if args.globals:
        for line in args.globals.read_text().splitlines():
            parts = line.split("\t")
            if len(parts) >= 2:
                binary_globals[parts[0]] = (parts[1], len(parts) > 2 and parts[2] == "protected")
    version_file = args.m2.parent / "VERSION"
    source_version = version_file.read_text().strip() if version_file.exists() else None

    # 1. All setup* registrations.
    regs = []
    for fname, text in srcs.items():
        regs.extend(find_registrations(fname, text))

    # 2. Typical-value annotations: name -> list of signatures.
    typical = defaultdict(list)
    for fname, text in srcs.items():
        for m in TYPICAL_RE.finditer(text):
            parts = [p.strip() for p in m.group(1).split(",")]
            if len(parts) >= 2:
                sig = {"args": parts[1:-1], "returns": parts[-1],
                       "at": f"d/{fname}:{line_of(text, m.start())}"}
                typical[parts[0]].append(sig)

    headers = header_connections(edir)

    names = {r["name"] for r in regs}
    core_refs, pkg_refs = scan_m2_refs(m2dir, pkgdir, names)

    # Raw functions that the m2 slice files call (a heuristic for T2).
    slice_seed_files = {"integers.m2", "rationals.m2", "enginering.m2", "monoids.m2",
                        "polyrings.m2", "matrix.m2", "matrix1.m2", "modules.m2",
                        "gb.m2", "factor.m2", "ringmap.m2", "quotring.m2"}

    raw_entries, other_entries = [], []
    for r in regs:
        name = r["name"]
        e = dict(r)
        e["source"] = f"d/{r['file']}:{r['line']}"
        del e["file"], e["line"]
        if r["kind"] == "setupfun":
            ident = r["target"].split(",")[0].strip()
            dfile, dline, body = find_definition(srcs, r["file"], ident)
            e["definition"] = f"d/{dfile}:{dline}" if dfile else None
            e.update(analyse_body(body))
        refs = core_refs.get(name, {})
        e["core_refs"] = dict(sorted(refs.items()))
        e["package_files_referencing"] = pkg_refs.get(name, 0)
        if trace is not None:
            # int = measured call count during Core load in the binary;
            # "untraceable" = in the binary but could not be wrapped;
            # "absent" = the binary does not define this name (version skew).
            if name in trace_excl:
                e["startup_calls"] = "untraceable"
            elif name in trace:
                e["startup_calls"] = trace[name]
            else:
                e["startup_calls"] = "absent"
        if binary_globals:
            bg = binary_globals.get(name)
            e["binary_class"] = bg[0] if bg else None
            e["binary_protected"] = bg[1] if bg else None
        if name in typical:
            e["typical_values"] = typical[name]

        if name.startswith("raw") and r["kind"] == "setupfun":
            e["c_headers"] = [dict(fn=fn, **headers[fn]) for fn in e.get("c_functions", [])
                              if fn in headers]
            sc = e.get("startup_calls")
            called = isinstance(sc, int) and sc > 0
            in_slice_files = any(f in slice_seed_files for f in refs)
            if called:
                tier = "T1"
            elif name in T2_CURATED or in_slice_files:
                tier = "T2"
            elif refs:
                tier = "T0"
            else:
                tier = "T3"
            e["tier"] = tier
            raw_entries.append(e)
        else:
            eff = sorted(k for k, s in EFFECTS.items() if name in s)
            eff += sorted(k for k, ps in EXTERNAL_PREFIXES.items()
                          if any(name.lower().startswith(p) for p in ps))
            e["effects"] = eff
            other_entries.append(e)

    # 3. D-level operators on Raw types (engine.dd), and typical-value operator
    #    signatures that mention Raw types (actors*.d).
    ops = []
    eng = srcs.get("engine.dd", "")
    for m in OP_DEF_RE.finditer(eng):
        tys = [t for t in (m.group("tx"), m.group("ty")) if t]
        ops.append({
            "operator": m.group("op"),
            "operands": tys,
            "returns": m.group("ret"),
            "may_fail": m.group("ret").endswith("OrNull"),
            "source": f"d/engine.dd:{line_of(eng, m.start())}",
        })
    op_typicals = []
    for name, sigs in typical.items():
        for s in sigs:
            if any(t.startswith("Raw") for t in s["args"] + [s["returns"]]):
                op_typicals.append({"name": name, **s})
    op_typicals.sort(key=lambda d: (d["name"], d["at"]))

    # 4. Raw classes.
    classes = []
    cls_text = srcs.get("classes.dd", "")
    for m in re.finditer(r'setupconst\("(Raw\w+)"\s*,\s*Expr\((\w+)\)\)', cls_text):
        classes.append({"name": m.group(1), "d_object": m.group(2),
                        "source": f"d/classes.dd:{line_of(cls_text, m.start())}"})

    raw_entries.sort(key=lambda e: e["name"])
    other_entries.sort(key=lambda e: (e["kind"], e["name"]))

    meta = {
        "generator": "scripts/m2core/scrape_d.py",
        "m2_source_version": source_version,
        "binary_version": args.binary_version,
        "note": "Heuristic regex extraction; every entry cites its source line.",
        "trace": args.trace.name if args.trace else None,
        "globals": args.globals.name if args.globals else None,
    }
    namespace_check = None
    if binary_globals:
        src_names = {r["name"] for r in regs if not r["named_by_symbol"]}
        only_src = sorted(src_names - binary_globals.keys())
        only_bin = sorted(binary_globals.keys() - src_names)
        keywords = sorted(n for n in only_bin if binary_globals[n][0] == "Keyword")
        startup_text = (m2dir / "startup.m2.in").read_text(errors="replace")
        by_startup = sorted(n for n in only_bin if n not in keywords and
                            re.search(r'(?m)^\s*' + re.escape(n) + r"\s*(=|:=)", startup_text))
        rest = sorted(set(only_bin) - set(keywords) - set(by_startup))
        namespace_check = {
            "source_registrations_missing_in_binary": only_src,
            "binary_only_keywords_and_operators": keywords,
            "binary_only_defined_in_startup_m2": by_startup,
            "binary_only_other": [f"{n}\t{binary_globals[n][0]}" for n in rest],
        }
    counts = defaultdict(int)
    for r in regs:
        counts[r["kind"]] += 1
    counts["setupfun_raw"] = len(raw_entries)
    tiers = defaultdict(int)
    for e in raw_entries:
        tiers[e["tier"]] += 1

    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "engine-interface.json").write_text(json.dumps({
        "meta": meta, "counts": dict(counts), "tiers": dict(sorted(tiers.items())),
        "raw_classes": classes, "raw_functions": raw_entries,
        "raw_operators": ops, "raw_typical_signatures": op_typicals,
    }, indent=1) + "\n")
    (args.out / "builtins.json").write_text(json.dumps({
        "meta": meta, "counts": dict(counts), "namespace_check": namespace_check,
        "builtins": other_entries,
    }, indent=1) + "\n")
    write_table(args.out / "engine-interface-table.md", raw_entries, ops, classes, tiers,
                trace is not None)

    dup = defaultdict(list)
    for r in regs:
        dup[r["name"]].append(f"{r['file']}:{r['line']}")
    dups = {k: v for k, v in dup.items() if len(v) > 1}
    print(f"registrations: {dict(counts)}", file=sys.stderr)
    print(f"raw tiers: {dict(tiers)}", file=sys.stderr)
    print(f"names registered more than once: {len(dups)}", file=sys.stderr)
    for k, v in sorted(dups.items()):
        print(f"  {k}: {', '.join(v)}", file=sys.stderr)
    return 0


def write_table(path: Path, raws, ops, classes, tiers, have_trace):
    out = ["<!-- Generated by scripts/m2core/scrape_d.py; do not edit by hand. -->",
           "# Engine interface: generated table", "",
           "See `engine-interface.md` for how to read this table and for the draft API.", "",
           "Tier counts: " + ", ".join(f"{k}={v}" for k, v in sorted(tiers.items())), "",
           "## Raw classes", "", "| class | D object | source |", "|---|---|---|"]
    out += [f"| `{c['name']}` | `{c['d_object']}` | {c['source']} |" for c in classes]
    out += ["", "## D-level operators on Raw values (engine.dd)", "",
            "| op | operands | returns | may fail | source |", "|---|---|---|---|---|"]
    out += [f"| `{o['operator']}` | {', '.join(o['operands'])} | {o['returns']} | "
            f"{'yes' if o['may_fail'] else ''} | {o['source']} |" for o in ops]
    for tier in ("T1", "T2", "T0", "T3"):
        rows = [e for e in raws if e["tier"] == tier]
        out += ["", f"## Tier {tier} ({len(rows)})", "",
                "| name | arity | args | C function(s) | result | fail | Core refs | "
                + ("startup calls | " if have_trace else "") + "source |",
                "|---|---|---|---|---|---|---|" + ("---|" if have_trace else "") + "---|"]
        for e in rows:
            argdesc = "; ".join(x for x in e.get("arg_errors", []) if "(" in x)[:120]
            pats = ", ".join(e.get("arg_patterns", []))
            refs = sum(e["core_refs"].values())
            cell_args = (pats + (" — " + argdesc if argdesc else "")).replace("|", "\\|")
            row = (f"| `{e['name']}` | {','.join(map(str, e.get('arities', []))) or '?'} | "
                   f"{cell_args} | {', '.join(e.get('c_functions', []))} | "
                   f"{', '.join(e.get('raw_results', [])) or ', '.join(e.get('c_return_types', []))} | "
                   f"{'yes' if e.get('may_fail') else ''} | {refs} | ")
            if have_trace:
                sc = e.get("startup_calls")
                row += f"{'' if sc is None else sc} | "
            row += f"{e['source']} |"
            out.append(row)
    path.write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    sys.exit(main())
