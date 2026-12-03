# M2Core prep 1: the interpreter/engine interface

Status: **draft for discussion** (prep work; no M2Core code exists yet).

This document approximates the API that sits between a reimplemented Macaulay2
interpreter (the D layer, `M2/Macaulay2/d`) and the engine (`M2/Macaulay2/e`).
M2Core is meant to reproduce the D layer in Lean. The engine behind this boundary
is swappable: a pure-Lean model engine first, and later FFI to `libengine` or an
RPC bridge to a running M2.

The full per-function catalog is generated, not written by hand:

| file | contents |
|---|---|
| [`engine-interface.json`](engine-interface.json) | every `raw*` builtin, the D operators on Raw values, the Raw classes, typical-value signatures |
| [`engine-interface-table.md`](engine-interface-table.md) | the same data as tables, grouped by tier |
| [`builtins.json`](builtins.json) | every non-raw registration (`setupfun`/`setupconst`/`setupvar`/`setupop`/`setup`), effect flags, namespace check |
| [`data/`](data) | measurements taken with the installed M2 binary (see [Measurements](#measurements)) |

To regenerate: `scripts/m2core/regen.sh <M2 repo>/M2/Macaulay2 [--measure]`.

Versions: the source is **1.26.06** (`M2` commit `1a37f6fe`). The installed binary
used for measurements is **1.25.11**.

## 1. What the boundary consists of

The interpreter and the engine meet in four places. All four belong to the
interface, not only the functions named `raw*`.

1. **`raw*` builtins.** There are 335 `setupfun("raw…")` registrations, mostly in
   `d/interface.dd` and the rest in `interface2.d`, `monoid.dd` and
   `monomial_ordering.dd`.
   - They follow one pattern: pattern-match the `Expr` argument (`when e is
     a:Sequence do … when a.0 is R:RawRingCell do …`), call a C function through
     `Ccode(...)`, and wrap the result with `toExpr`.
   - A return type ending in `…OrNull` means the engine may fail. On failure the
     interpreter raises an error carrying `engineErrorMessage()`.
2. **D-level operators on Raw values.** These are `+ - * // % ^` on
   `RawRingElement`, `RawMatrix`, `RawMutableMatrix`, `RawMonomial` and
   `RawMonomialIdeal`, declared in `d/engine.dd:109–232` (25 overloads). The
   generic operator code in `d/actors.d` dispatches to them.
   - They have no `raw` name, but the m2 library depends on them. For example,
     `RingElement + RingElement` in `m2/enginering.m2` evaluates
     `raw x + raw y`.
   - The `-- # typical value:` comments in `actors*.d` record their signatures.
     `raw_typical_signatures` in the JSON lists them.
3. **Raw classes.** There are 19 constants (`RawObject`, `RawRing`,
   `RawRingElement`, `RawMatrix`, …; `d/classes.dd:31–51`). They are ordinary
   `Type`s with parent `RawObject`. The m2 library installs methods on them
   (`ring RawRingElement := rawRing`), so they must exist from boot.
4. **Generic services on every Raw value.** These come from the interpreter's
   core operations, not from named builtins:
   - **`hash`:** `d/basic.d:47–66` calls `rawRingHash`, `rawMatrixHash`, …
     Hashes must be stable within a session, because Raw values are used as
     hash-table keys.
   - **`===`:** `d/equality.dd`. `RawRing` compares by identity.
     `RawRingElement`, `RawMatrix`, `RawFreeModule` and `RawMonomialIdeal`
     compare by engine-side structural equality (`IM2_*_is_equal`). Mutable
     matrices and complexes are never `===`.
     - This means **`hash` and `===` must agree**, which is a contract on any
       engine backend.
   - **Printing:** `toString`/`net` (`d/actors4.d:1004–1019`) calls
     `IM2_*_to_string`.

The m2 library connects these raw objects to the user-facing types. It stores
them under fixed keys of high-level hash tables: `R.RawRing`, `M.RawMonoid`,
`M.RawMonomialOrdering`, `m.RawMatrix`, `G.RawComputation`. The method `raw`
extracts them. Above that layer, everything (rings, ideals, modules, Gröbner
bases) is m2 code.

## 2. Tiers: what is needed when

Each `raw*` function gets a tier.

| tier | meaning | count |
|---|---|---|
| **T1** | Actually **called** while the real Core loads (measured, see below) | 11 |
| **T2** | Needed for the first math slice: ZZ/QQ/ZZ/p, polynomial rings with monomial orders, arithmetic, matrices, Gröbner bases, gcd/factor. Curated set, plus anything referenced from the slice m2 files (`enginering`, `monoids`, `polyrings`, `matrix*`, `modules`, `gb`, `factor`, `ringmap`, `quotring`, `integers`, `rationals`) | 118 |
| **T0** | Referenced by Core m2 code but not called at startup. It only has to **exist** as a value of class `CompiledFunction` (and may be installed as a method) | 76 |
| **T3** | Not referenced by Core (packages only, or unused) | 130 |

**Key result:** a real Core load calls only **11** distinct `raw*` functions:
- `rawZZ` (2 calls)
- `rawQQ`
- `rawARingZZFlint` (2)
- `rawARingQQFlint`
- `rawMonomialOrdering`
- `rawMakeMonomial`
- `rawMonoid`
- `rawPolynomialRing`
- `rawFreeModule`
- `rawRank`
- `rawFromNumber` (8 calls)

It also uses the D-level operators on whatever these return.

**Every other raw builtin only needs to exist during startup.** This supports the
plan of typed stubs: an unimplemented raw builtin is still bound to a
`CompiledFunction`, and calling it produces a counted "unimplemented raw X" error
or, in lenient mode, an opaque handle.

Caveats:
- The tier is a heuristic. T0/T2 come from static references and are not
  transitive.
- T1 is measured on the 1.25.11 binary and covers Core.m2 up to `exports.m2`
  (see [Measurements](#measurements)).

## 3. Per-entry data (JSON fields)

For each `raw*` function, `engine-interface.json` has:

| field | meaning |
|---|---|
| `source`, `definition` | registration and D definition, as `d/file:line` |
| `arities` | arities checked by `length(a) == n` / `WrongNumArgs(n)`. `?` if not detected (e.g. dispatch on a `List`) |
| `arg_patterns` | Expr cell types the body matches on (`RawRingCell`, `ZZcell`, `Sequence`, …) |
| `arg_errors` | the `WrongArg…(n, "description")` calls. These are the best human-readable description of each argument |
| `c_functions`, `c_return_types` | C entry points called via `Ccode(T, "fn(")` and their D-side result types |
| `c_headers` | declaration and header location in `e/interface/*.h` |
| `raw_results` | Raw result kinds (`RawRing`, `RawMatrix`, …) |
| `may_fail` | the result is `…OrNull` (engine error possible) |
| `core_refs` | references per Core m2 file (comments excluded) |
| `package_files_referencing` | number of package files mentioning the name |
| `startup_calls` | measured call count during Core load; `"untraceable"` or `"absent"` (not in the binary) |
| `binary_class`, `binary_protected` | class and protection of the name in `M2 --no-core` (1.25.11) |
| `tier` | T0–T3 as above |

Extraction is regex-based, so it is approximate. Monoid and monomial-ordering
construction (`d/monoid.dd`, `d/monomial_ordering.dd`) go through D helper
functions rather than a direct `Ccode` call, so their `c_functions` are empty.
Read the cited source for those.

## 4. Draft Lean API (sketch, not compiled)

The interpreter sees engine objects only as opaque handles tagged with a kind.
The engine is a class over a state type, so that:
- the reference instance is pure (`StateT`)
- the fast instance can be `IO` (FFI), or a pure model run natively

```lean
namespace M2Core.Engine

/-- One constructor per Raw class in d/classes.dd. -/
inductive RawKind
  | monomial | monomialOrdering | monoid | ring | ringElement | ringMap
  | freeModule | matrix | mutableMatrix | mutableComplex | computation
  | monomialIdeal | straightLineProgram | slEvaluator | slProgram
  | homotopy | pathTracker | pointArray
deriving DecidableEq, Repr

/-- Interpreter-side handle: kind + index into engine state. -/
structure Handle where
  kind : RawKind
  id   : Nat

/-- Values crossing the boundary. Mirrors the Expr shapes the d/ wrappers accept
and return (ints, bignums, rationals, strings, sequences, arrays of ints,
handles, booleans). Floating-point/interval kinds are deferred. -/
inductive Arg
  | zz (n : Int) | qq (q : Rat) | str (s : String) | bool (b : Bool)
  | handle (h : Handle) | seq (xs : Array Arg) | list (xs : Array Arg) | null

/-- Engine failure = the `…OrNull` + engineErrorMessage() path. -/
structure EngineError where
  message : String

class Engine (m : Type → Type) where
  /-- Generic services (§1.4). Contract: `equal a b → hash a = hash b`. -/
  hash     : Handle → m UInt32
  equal    : Handle → Handle → m Bool        -- engine-side structural ===
  toString : Handle → m String
  /-- D-level operators (§1.2), keyed by operator symbol and operand kinds. -/
  binop    : String → Arg → Arg → m (Except EngineError Arg)
  unop     : String → Arg → m (Except EngineError Arg)
  /-- Named raw builtins (§1.1), dispatched by name. Unknown names are not an
  engine concern: the interpreter's registry decides stub vs. error. -/
  call     : String → Array Arg → m (Except EngineError Arg)
```

Generic `call` by name keeps the class small and lets codegen from
`engine-interface.json` produce the registry. Typed per-area interfaces sit
behind it. Their first groupings, in implementation order:

| area | first functions (T1 in **bold**) | notes |
|---|---|---|
| coefficient rings | **`rawZZ`**, **`rawQQ`**, **`rawARingZZFlint`**, **`rawARingQQFlint`**, `rawZZp`, `rawARingZZp(Flint)`, `rawARingGaloisField`, `rawCharacteristic` | ZZ/QQ are created at load time |
| monomial orders & monoids | **`rawMonomialOrdering`**, **`rawMonoid`**, **`rawMakeMonomial`**, `rawProductMonomialOrdering`, `rawNumberOfVariables`, `rawSparseListFormMonomial`, `rawCompareMonomial` | `rawMonomialOrdering` takes a *list of options* (`GRevLex => {…}`, `Weights => …`), see `d/monomial_ordering.dd` |
| rings | **`rawPolynomialRing`**, `rawQuotientRing`, `rawFraction`, `rawRing`, `rawAmbientRing`, `rawIsField`, `rawDeclareField`, `rawSkewPolynomialRing`, `rawWeylAlgebra` | the degrees ring is a polynomial ring built at startup |
| ring elements | **`rawFromNumber`**, `rawRingVar`, `rawToInteger`, `rawToRational`, `rawPairs`, `rawGetTerms`, `rawTerm`, `rawLeadCoefficient`, `rawLeadMonomial`, `rawMultiDegree`, `rawIsZero`, `rawIsHomogeneous`, `rawHomogenize`, `rawPromote`, `rawLift`, `rawDivMod`, `rawNumerator`, `rawDenominator` + operators `+ - * // % ^` | arithmetic is mostly operators, not `raw*` calls |
| free modules & matrices | **`rawFreeModule`**, **`rawRank`**, `rawMatrix1/2`, `rawSparseMatrix1/2`, `rawMatrixEntry`, `rawIdentity`, `rawZero`, `rawSource`, `rawTarget`, `rawNumberOfRows/Columns`, `rawConcat`, `rawDirectSum`, `rawSubmatrix`, `rawReshape`, `rawTensor`, `rawDual`, `rawCoefficients`, `rawMonomials` + matrix operators | |
| ring maps | `rawRingMap`, `rawRingMapEval` | |
| Gröbner bases | `rawGB`, `rawStartComputation`, `rawStatus1/2`, `rawGBGetMatrix`, `rawGBGetLeadTerms`, `rawGBChangeOfBasis`, `rawGBSyzygies`, `rawGBMinimalGenerators`, `rawGBMatrixRemainder`, `rawGBMatrixLift`, `rawGBContains`, `rawGBForce`, `rawMarkedGB`, `rawGBSetStop` | stateful `RawComputation`: create, then run, then query |
| gcd & factoring | `rawGCD`, `rawExtendedGCD`, `rawFactor`, `rawZZfactor`, `rawCharSeries`, `rawPseudoRemainder` | `rawFactor` goes through factory (`e/interface/factory.h`) |
| deferred | numerics (RR/CC/intervals), mutable matrices & linear algebra, resolutions, monomial ideals (Frobby), NAG/SLP, Schubert, tropical | T0/T3; typed stubs only |

### Backend feasibility

| backend | strengths | gaps |
|---|---|---|
| **Lean model** (first) | pure; kernel-evaluable on small inputs; reuse `Interpreter/KernelPolynomial.lean` grevlex QQ arithmetic | must implement monomial orders, ZZ/p, matrices, GB from scratch. `hash`/`===` are under our control |
| **FFI to libengine** | full fidelity, fast | links a large C++ stack (flint, factory, mathic, …); handles are pointers and need GC/finalizers; IO-only |
| **RPC to running M2** | full fidelity with no linking (an M2 process is already used by `Macaulean/Macaulay2.lean`) | one round trip per call; handles live remotely; startup's ~20 named raw calls (plus operator calls) are fine, arithmetic-heavy code is not |

## 5. Non-raw builtins (companion catalog)

`builtins.json` covers the rest of the D layer.

| kind | count | notes |
|---|---|---|
| `setupfun` (non-raw) | 406 | |
| `setupconst` | 115 | includes 19 Raw classes and the core types |
| `setupvar` | 34 | |
| `setupvarThread` | 9 | `currentFileName`, `currentFileDirectory`, `loadDepth`, … |
| `setupop` | 24 | keyword operators such as `return`, `break`, `time` |
| `setup` | 74 | binary/unary operator symbols |

Each entry includes source, definition, argument patterns, typical-value
signatures where annotated, Core references, measured startup calls, and an
`effects` flag (`fs-read`, `fs-write`, `env`, `clock`, `process`, `threads`,
`random`, `python`/`mysql`/`xml`/`ffi`). The effect flags feed
[pure-loading.md](pure-loading.md). `unprotected: true` marks the builtins that
the D layer registers with `.Protected = false` so that Core can overload them
(math functions, `select`, `pack`, `format`, …).

**Measured:** the real Core load calls only **73** distinct non-raw builtins (84
counting the 11 raw ones), out of 703 compiled functions in the binary's no-core
namespace. One of the 73, `openOut`, is called only by the tracer itself. These are the
first implementation targets after the evaluator core:
- the method machinery: `installMethod`, `lookup`, `newmethod1`, `newmethod1234c`
- hash-table and list operations: `apply`, `scan`, `select`, `keys`, `pairs`,
  `hashTable`, `join`, `splice`, …
- string operations: `concatenate`, `regex`, `replace`, `separate`, `substring`,
  `ascii`, …
- introspection: `frame`, `localDictionaries`, `functionBody`, `value'`,
  `getGlobalSymbol`, …
- files: `simpleLoad`, `get`, `fileExists`, `fileTime`, `realpath`,
  `minimizeFilename`, …

`builtins.json` has the exact list, with call counts.

### Namespace check (source 1.26.06 vs. binary 1.25.11)

Core.m2 checks the global namespace, e.g. `class between === Symbol` and
`class RawMutableMatrix =!= Type → error`. M2Core must therefore reproduce it
exactly. `builtins.json → namespace_check` reconciles the scraped registrations
against the binary's `M2 --no-core` dictionary (1136 names). Every difference
falls into a known bucket:
- **153 keywords and operators.** These come from `d/binding.d`, not from
  `setup*`. M2Core's binder must create them.
- **71 globals defined by `startup.m2.in`** (`path`, `loadCore`, `tryLoad`,
  `concatPath`, …). These come for free once startup.m2 runs.
- **50 symbols with no value** (`GRevLex`, `Weights`, `ReverseDictionary`,
  `NewMethod`, …), created by D code via symbol creation rather than `setup*`.
  Prep for Subproject A: scrape these from `d/` as well (TODO).
- **2 values defined in `startup.m2.in` in a form the heuristic misses**
  (`currentPrompts`, `gitversion`).
- **3 renamed between versions** (`left`/`right`/`midpoint` in 1.25.11 vs.
  `left0`/`right0`/`midpoint0` in 1.26.06).
- **24 registrations that are new in 1.26.06** (`rawCCi`, `parse`,
  `lockFunction`, `Mutex`, …).

## Measurements

Both scripts run the installed binary with `M2 --no-core` and drive the Core load
themselves.

- **`scripts/m2core/trace_startup.sh`**
  → `data/startup-builtin-calls-M2-<ver>.tsv`
  - Builtins are protected and cannot be rebound. So the script creates a fresh
    `GlobalDictionary` at the front of `dictionaryPath` and binds each name there
    to a counting wrapper. Then it calls startup's own `loadCore path`.
  - The load runs through the full loadsequence. It stops at `exports.m2`, which
    expects the names in Core's own dictionary. The counts therefore exclude
    `exports.m2` and the rest of `Core.m2` after it, and also calls made by
    `startup.m2` before Core.
  - 38 builtins cannot be wrapped (`data/startup-trace-excluded.txt`).
    - Four are erased and redefined by Core: `flatten`, `exit`, `numerator`,
      `denominator`.
    - The rest are math functions such as `sin` and `Gamma`. They are
      registered unprotected, and `m2/typicalvalues.m2` replaces them with
      methods via `globalAssign(baseName k, …)`. A wrapper closure has no base
      name, so the load fails with "baseName: no base name available". The list
      was found by bisection.
  - `openOut` appears in the counts only because the tracer itself uses it.
- **`scripts/m2core/dump_globals.m2`** → `data/nocore-globals-M2-<ver>.tsv`:
  name, class of value, and protection, for every symbol in the no-core global
  dictionary.

## Open questions

1. **API granularity.** The draft uses a single name-dispatched `call`. Do we want
   typed per-area classes from the start, or generate them later from the JSON?
2. **Hash stability.** Real M2 hashes Raw rings by a sequence number and elements
   by content. Should the Lean model copy those algorithms? Copying them is only
   needed if some m2 output depends on hash order (e.g. iteration order of hash
   tables printed during tests).
3. **Mutable matrices and computations.** These are stateful engine objects. In
   the pure instance they live in the engine state. Is that acceptable for the
   reference semantics?
4. **Version pinning.** We have a 1.26.06 source and a 1.25.11 binary. Which
   version is normative for the startup corpus? The namespace differences are
   small but real.
