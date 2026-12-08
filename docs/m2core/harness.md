# M2Core prep 3: Corpus and harness specification

Status: **specification draft.** The harness itself is built in Subprojects A–C.

M2Core's top-level goal is to load as much of the real Macaulay2 startup as
possible, and to keep that number from going down. This document fixes:
- **what we run** (the corpora)
- **what we measure** (definitions and the report format)
- **how we compare against real Macaulay2** (oracles and differential tests)

## 1. Pinned inputs

| input | version | where |
|---|---|---|
| D-layer sources (normative for M2Core) | 1.26.06, `M2` commit `1a37f6fe` | `M2/M2/Macaulay2/d` |
| Core and package sources (load corpus) | same commit | `M2/M2/Macaulay2/m2`, `…/packages` |
| Reference binary (oracle) | 1.25.11 | `/usr/bin/M2`, data in `/usr/share/Macaulay2` |
| Language spec | as given | `Macaulay2-language-spec.md` (Appendix B lists 1.25.11 vs 1.26.06 differences) |

Every report records:
- the source commit
- the VFS image hash ([pure-loading.md](pure-loading.md) §3.4)
- the binary version used for oracle data

When the source or the binary changes, the oracle data in `docs/m2core/data/` is
regenerated with `scripts/m2core/regen.sh <M2>/M2/Macaulay2 --measure`. The diff
is reviewed in the same commit.

**Version policy.** Tests that call real M2 may run against a different version
than the pinned source. Both versions are recorded in the report, and known
differences are tagged. Between `release-1.25.11` and `release-1.26.06` the raw
interface gained 9 functions and lost none; the C++ engine was not compared.

## 2. Corpora

| id | contents | size | used by |
|---|---|---|---|
| **P-core** | `m2/*.m2` + `m2/startup.m2.in` | 98 files, ~27k lines | parser (A), binder (A) |
| **P-pkg** | every `.m2` under `packages/` | 2237 files, ~869k lines | parser robustness (A) |
| **P-tests** | `tests/normal/*.m2`, `tests/engine/*.m2` | ~400 files | parser; later differential evaluation |
| **L-core** | the startup sequence `startup.m2` → `Core.m2` → `loadsequence` (95 files) → `exports.m2` → end of `Core.m2`, run as `M2 -q --no-preload` | 99 files read by the real binary | load metric (B–E) |
| **L-preload** | L-core plus `runStartFunctions` loading the preloaded packages | +23 packages, +159 files | later load metric (F) |
| **L-pkg(X)** | L-core plus `needsPackage "X"`, for a short list X = `Saturation`, `Elimination`, `PrimaryDecomposition` | per package | package loading (F) |
| **S-lang** | language snippets: the ✔ examples from the spec, and hand-written cases for each §2–§6 construct | grows over time | differential tests (G) |
| **S-math** | first-slice snippets, e.g. `R = QQ[x,y]; (x+y)^2`, `gb ideal(...)`, `factor(...)` | grows over time | engine (E), differential tests (G) |

## 3. Metrics and definitions

### 3.1 Parse metric (P-*)

For each file, the result is either `ok`, or the first parse error (line:col and
message) together with the number of top-level statements parsed before it.

A **top-level statement** is one iteration of M2Core's file reader, the
equivalent of one `readeval` step in `d/interp.dd`. That is, one complete parse
tree read in file (non-interactive) mode. M2Core's reader is the definition.
Golden counts can be checked by hand on small files, because real M2 does not
expose this count.

Two things follow `readeval4` and the loading order:
- a statement that is the bare symbol `end` is counted and ends the file, since
  M2 reads no further (`--past-end` parses on, for inspection only);
- `m2/exports.m2` exports words such as `→` and `≤` as synonyms of operators,
  which then parse like them. P-core is read without these synonyms, all other
  corpora with them.

`m2core-parse` also binds every statement (scoping and conversion to `Code`,
without evaluating it), in a fresh boot dictionary with a file scope per file.
A file is `ok` when it parses and binds; the error class says which step failed
(`parse` or `lexical` against `bind`). `--parse-only` skips binding, and `--code` prints
the bound code with its frames.

Because nothing is evaluated, changes that a file makes to `dictionaryPath`, to
dictionaries or to synonyms do not affect how its later statements are bound.

### 3.2 Load metric (L-*)

The harness runs the startup with the reference or fast instance and a
`PureWorld` or `IOWorld`. It records, **for each file loaded** (in load order,
including nested `needs`):
- `statements_total`, `statements_ok`
- the first error: line:col, message and error class

There are two modes:
- **strict**: real M2 semantics. An error aborts the file, and the error
  propagates through `needs`/`load` to the caller. This is the number that
  matters at the end.
- **lenient** (default during development): a failing statement is logged and
  skipped, and loading continues. This lets work on later files go on while
  earlier files are incomplete. Lenient counts are an **upper bound** and are
  never reported as "files loaded".

The headline numbers:
- `files_fully_loaded_strict`
- `statements_ok_lenient / statements_total`
- `furthest_file_strict`: the last loadsequence file reached

### 3.3 Diagnostics histograms

Each report includes:
- **unimplemented builtins**: name, call count, first call site. Tiers come from
  [`builtins.json`](builtins.json).
- **unimplemented raw functions**: name, tier (from
  [`engine-interface.json`](engine-interface.json)), count, first call site.
- **errors by class**: parse, unbound symbol, no method, type error, engine,
  world-miss (file not in the VFS), stub (effect not available in pure mode),
  fuel.
- **world misses**: every path probed that the VFS does not contain, so that
  missing image content shows up.

Prioritization rule: the next work item is the top entry of these histograms,
weighted by how early in the load sequence it first occurs.

### 3.4 Oracle comparisons after loading

These are available once a load completes, or partially in lenient mode.

| oracle | data file | check |
|---|---|---|
| global namespace before Core | `data/nocore-globals-M2-1.25.11.tsv` | M2Core's boot dictionary has the same names, value classes and protection. Known version differences are listed in `builtins.json → namespace_check` |
| state after Core | `data/core-dictionary-M2-1.25.11.tsv` (5358 rows: 2766 exported, 2592 private, with value class) | each symbol exists and its value has the same class. Report missing, extra and class mismatches |
| builtin calls during the Core load | `data/startup-builtin-calls-M2-1.25.11.tsv` | M2Core's own counts, from the `IOWorld` recorder and the builtin registry. The *set* of builtins called should match, and the counts should be close. Large differences point to dispatch bugs |
| files touched | `data/fs/startup-nopreload.*` | M2Core's world-recorder trace lists the same files, in the same order, with the same positive and negative probe outcomes for package and Core paths |

## 4. Report format

`lake exe m2core-load` writes JSON. The format is a sketch, to be fixed in
Subproject B.

```json
{
  "m2core_commit": "…", "m2_source_commit": "1a37f6fe", "vfs_image": "sha256:…",
  "instance": "fast|reference", "world": "pure|io", "mode": "strict|lenient",
  "scenario": "L-core",
  "summary": { "files_fully_loaded_strict": 0, "furthest_file_strict": "…",
               "statements_ok_lenient": 0, "statements_total": 0, "seconds": 0.0 },
  "files": [ { "path": "/M2/share/Macaulay2/Core/classes.m2", "depth": 2,
               "statements_total": 0, "statements_ok": 0,
               "first_error": { "line": 0, "col": 0, "class": "no-method", "message": "…" } } ],
  "unimplemented_builtins": [ { "name": "…", "count": 0, "first_site": "file:line:col" } ],
  "unimplemented_raw": [ { "name": "…", "tier": "T1", "count": 0, "first_site": "…" } ],
  "errors_by_class": { "no-method": 0 },
  "world_misses": [ "…" ],
  "oracle": { "core_dictionary": { "missing": 0, "extra": 0, "class_mismatch": 0 } }
}
```

Command line:

```
lake exe m2core-load [--scenario L-core|L-preload|L-pkg:<Pkg>] [--strict|--lenient]
                     [--instance fast|reference] [--world pure|io]
                     [--m2-src <path>] [--image <vfs image>] [--json <out>] [--baseline <json>]
```

`m2core-parse` is the same tool for the P-* corpora. Its per-file results go into
the same JSON shape (with `ok` in place of `statements_total`, which is unknown
for a file that fails to parse). When several corpora are run, the report is a
list with one object per corpus. `lake exe m2core-parse` without arguments lists
the options.

```
lake exe m2core-parse --corpus all --baseline docs/m2core/baselines   # check
lake exe m2core-parse --corpus all --write-baseline docs/m2core/baselines
python3 scripts/m2core/diff_grouping.py      # grouping and acceptance against M2
lake exe m2core-parse --corpus all --json r.json &&
  python3 scripts/m2core/check_parse_errors.py r.json <M2>/M2/Macaulay2
python3 scripts/m2core/diff_binding.py       # scoping, slots, code, bind errors against M2
```

## 5. Regression rule

Baselines are committed as `docs/m2core/baselines/<scenario>.json`, holding the
summary and per-file statement counts only. A run fails if any of these happens:
- `files_fully_loaded_strict` goes down
- any file's `statements_ok` goes down (in either mode)
- a P-core file stops parsing
- an oracle mismatch count goes up

Improvements are accepted by updating the baseline in the same commit.

## 6. Differential testing against real Macaulay2 (S-*)

- **Snippet format.** Each snippet has an id and M2 source. Optionally it also
  has the expected class and value, and a `skew` note if 1.25.11 and 1.26.06
  are known to differ (from spec Appendix B or `namespace_check`).
- **Running real M2.** Use one process per batch:
  - start `M2 -q --no-preload --no-readline --silent --no-randomize`
  - feed snippets separated by a sentinel
  - capture `toExternalString` of each result (or of the error message) plus
    `toString class`

  The existing JSON-RPC server in `Macaulean/Macaulay2.lean` / `m2/Macaulean.m2`
  (`evalValueTree`) can be extended with a method that returns this pair. Its
  current typed wire format only covers ZZ/QQ/Boolean/List.
- **Comparison.**
  - Equal class names, and equal `toExternalString`.
  - For errors, both sides fail, and the messages are compared after
    normalizing positions.
  - Printed forms are compared only once M2Core loads Core, because printing is
    library code (`net`, `toString` methods).
  - Before that point, only language-level snippets whose results are
    D-level values (ZZ, QQ, String, List, Sequence, Boolean, null, HashTable
    keys) are compared, and `simpleToString` is used on both sides.
- **Reference vs. fast agreement.** S-* snippets and small L-pkg scenarios run on
  both instances with the same `PureWorld`. They must agree on:
  - every result value
  - the reachable heap, after renumbering object ids canonically
  - the final world state (overlay, clock)
  - the error class and position
- **Kernel tests.** For a few small S-lang snippets, the reference instance also
  carries a `decide`/`rfl` theorem, following
  `MacauleanTest/InterpreterX.lean`. These must stay small enough that the
  kernel can evaluate them; the minimal boot profile is in pure-loading.md
  §3.6(c).

Tests go in `MacauleanTest/M2Core*.lean`, using the existing four-file pattern
(kernel proofs, `#guard_msgs` worksheets, differential `*M2.lean`, import-leak
checks).

## 7. What exists already

| artifact | status |
|---|---|
| `scripts/m2core/scrape_d.py`, `regen.sh` | done: catalogs of all D registrations, raw tiers, namespace check |
| `scripts/m2core/trace_startup.{sh,m2}` | done: measured builtin calls during the real Core load |
| `scripts/m2core/dump_globals.m2` | done: no-core namespace oracle |
| `scripts/m2core/dump_core_dictionary.m2` | done: post-Core namespace oracle |
| `scripts/m2core/fs_manifest.py` | done: file and process trace of real startup and package loads |
| `m2core-parse`, baselines in `baselines/P-*.json` | done |
| `scripts/m2core/diff_grouping.py`, `check_parse_errors.py` | done: parser against real M2 (grouping, acceptance, error positions) |
| `scripts/m2core/diff_binding.py`, `gen_boot.py` | done: binder against real M2; generator of the boot dictionary |
| `m2core-load` | to do (Subproject B) |
| snippet corpora S-lang / S-math | to do (Subproject G); seed from the spec's ✔ examples |
