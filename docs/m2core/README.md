# M2Core: preparation

M2Core is a planned reimplementation of the Macaulay2 **interpreter** (the D
layer, `M2/Macaulay2/d`) in Lean.
- The semantic boundary is the **interpreter/engine interface**: the `raw*`
  builtins and the D operators on Raw values.
- On top, the real M2 startup files run unchanged: `startup.m2` → `Core.m2` →
  `loadsequence`.
- Below, the engine can be swapped: a pure-Lean model engine first, FFI or RPC
  later.
- There are two executions of one evaluator: a total, kernel-evaluable reference
  instance and a fast compiled instance.

M2Core is separate from the existing `Macaulean/Interpreter` DSL and the
`Verification` layer, and leaves both untouched.

This directory holds the **prep work** done before implementation.

| doc | prep stage | contents |
|---|---|---|
| [engine-interface.md](engine-interface.md) | 1 | the approximate interpreter/engine API, tiers, draft Lean `Engine` class, backend comparison, namespace check |
| [pure-loading.md](pure-loading.md) | 2 | how file and package loading works, measured, and the pure-mode design (`World`, `PureWorld` VFS, virtual layout, images, startup snapshots) |
| [harness.md](harness.md) | 3 | corpora, load and parse metrics, report format, regression rule, oracles, differential-testing protocol |

The boot dictionary, `Macaulean/M2Core/BootNames.lean`, is generated too. It
holds the symbols that exist before `startup.m2` runs: keywords and operators,
the D layer's symbols without a value, and every `setup*` registration. Names
that `startup.m2` defines are left for running it. `gen_boot.py --check` lists
the differences from the `--no-core` dump of the installed binary.

Generated data (regenerate with `scripts/m2core/regen.sh <M2>/M2/Macaulay2 [--measure]`):

| file | from |
|---|---|
| `engine-interface.json`, `engine-interface-table.md` | `scrape_d.py`: every `raw*` builtin, Raw operators and classes |
| `builtins.json` | `scrape_d.py`: every other D registration, effect flags, namespace check |
| `data/startup-builtin-calls-M2-*.tsv`, `data/startup-trace-excluded.txt` | `trace_startup.sh`: builtin calls during a real Core load |
| `data/nocore-globals-M2-*.tsv` | `dump_globals.m2`: the `M2 --no-core` namespace |
| `data/core-dictionary-M2-*.tsv` | `dump_core_dictionary.m2`: the namespace after Core loads |
| `data/fs/*` | `fs_manifest.py`: file probes, reads and subprocesses of real startup and package loads |

## Planned subprojects (after prep)

| id | subproject | depends on |
|---|---|---|
| A | front end: lexer, Pratt parser, binder, parse tree → code | harness (P-* corpora) |
| B | World and loading: `World`, `PureWorld`/`IOWorld`, `simpleLoad`, VFS images, load harness | pure-loading.md |
| C | evaluator core: values, heap, classes, method dispatch, `new`, abrupt completions, two monad instances | A |
| D | non-raw builtin library, prioritized by the measured startup calls | C, builtins.json |
| E | engine: `Engine` class, typed stubs, Lean model engine | C, engine-interface.md |
| F | packages, preloading, the `m2core` Lean DSL | B–E |
| G | verification: differential tests, reference vs. fast agreement, kernel proofs | runs alongside, from C onward |
