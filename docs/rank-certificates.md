# Rank certificates

Many results in algebraic geometry reduce to finitely many statements of the form
"this explicit integer matrix has rank at least `k`": base cases of inductions on
secant varieties, identifiability checks, dimension counts at a chosen point
followed by semicontinuity. Macaulay2 computes such ranks quickly; Lean can check
a certificate for them in the kernel, without trusting Macaulay2.

## The certificate

For an `m × n` integer matrix `A`, a certificate (`RankCertificate.Cert`) consists of

* row indices `rows` and column indices `cols`, both of length `k`,
* a modulus `p ≥ 2`, and
* a `k × k` matrix `B` of natural numbers with `B · A[rows, cols] ≡ 1 (mod p)`.

Then `det A[rows, cols]` is a unit mod `p`, hence a nonzero integer, so `A` has
rank at least `k` over every field of characteristic zero. It is also nonzero mod
every prime dividing `p`, so when `p` is prime (as `2³¹ - 1` is), `A` has rank at
least `k` over every field of characteristic `p` too. Working mod `p` keeps
the entries of `B` below `p` and the check in natural-number arithmetic, which the
kernel performs with GMP.

## Pieces

| Module | Needs | Contents |
|---|---|---|
| `RankCertificate.Basic` | nothing | `Cert`, the checker `check`, `ofRows`, chunk lemmas |
| `RankCertificate.Client` | the server | `Macaulay2.rankCertificate`, `Cert.toLean` |
| `MacauleanMathlib.RankCertificate` | Mathlib | soundness: `le_rank_of_check`, `rank_eq_of_check`, `le_rank_of_check_of_charP` |
| `rankCertificate` in `m2/Macaulean.m2` | Macaulay2 | column/row rank profiles mod `2³¹ - 1`, and the inverse |

The modules `RankCertificate.*` form their own library, `RankCertificate`, which is not
precompiled: importing `RankCertificate.Basic` does not build the rest of Macaulean.

## Workflow

Certificates are computed once and written to Lean source, so that building a
project does not need Macaulay2:

```lean
import RankCertificate

def main : IO Unit := do
  let m2 ← globalM2Server
  let A : List (List Int) := [[1, 2, 3], [2, 4, 6], [0, 1, -1]]
  let c ← m2.rankCertificate A
  IO.FS.writeFile "MyCert.lean" <| "import RankCertificate.Basic\n\n" ++
    s!"def myMatrix : List (List Int) := {A}\n\n" ++
    c.toLean "my" "RankCertificate.ofRows myMatrix" "3" "3"
```

The generated file contains `myCheck : RankCertificate.check (ofRows myMatrix) 3 3 myCert = true`,
proved by `decide +kernel`, and soundness turns it into a rank bound:

```lean
import MacauleanMathlib

example : 2 ≤ ((RankCertificate.toMatrix (RankCertificate.ofRows myMatrix) 3 3).map
    (Int.cast : ℤ → ℚ)).rank :=
  RankCertificate.le_rank_of_check myCheck
```

The matrix may be given by any computable entry function `Nat → Nat → Int`, not
only by its rows: a project typically defines the matrix of interest (tangent
vectors at integer points, say) once, and relates it to the objects of its
theorems by a separate lemma.

## Memory

The kernel keeps every intermediate term of a declaration while checking it, so
its memory grows with the size of the computation (about 15 KB per multiply-add).
`Cert.toLean` therefore splits the rows of `B` into chunks of about
`chunkBudget` multiply-adds (150 000 by default), each checked in its own
declaration and combined by `checkRows_append`. Files that import each other are
checked one at a time by Lake, which bounds the peak memory of a build.

For example, the base cases of the Alexander–Hirschowitz theorem in
[terracini-lean](https://github.com/d-torrance/terracini-lean) include `166 × 166`
minors; the largest takes under five minutes to check, with a few
gigabytes of memory.

## Using `MacauleanMathlib`

`MacauleanMathlib` lives in a subdirectory so that Macaulean itself does not depend
on Mathlib. A project that already depends on Mathlib requires it with

```lean
require MacauleanMathlib from git
  "https://github.com/Macaulean/Macaulean" @ "<commit>" / "MacauleanMathlib"
```

which brings Macaulean along. The project's own Mathlib requirement takes
precedence over the one pinned by `MacauleanMathlib`.
