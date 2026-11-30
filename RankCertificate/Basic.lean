module

/-!
# Rank certificates: the checker

A *rank certificate* for an integer matrix `A` (given by its entry function) consists of row
indices `rows`, column indices `cols` (both of length `k`), a modulus `p ≥ 2`, and a `k × k`
matrix `B` of natural numbers with `B · A[rows, cols] ≡ 1 (mod p)`. Then `det A[rows, cols]` is a
unit mod `p`, hence a nonzero integer, so `A` has rank at least `k` over every field of
characteristic zero, and also over every field whose characteristic divides `p`.

Macaulay2 computes certificates (the `rankCertificate` method of the Macaulean server; see
`RankCertificate.Client`). This file is in its own library, `RankCertificate`, which is not
precompiled and imports nothing, so a project that only checks certificates does not build the
rest of Macaulean. This file contains only the checker, `check`, a plain
computable function: `check A m n c = true` is proved by `decide +kernel`, so neither
Macaulay2 nor its output is trusted. Working mod `p` keeps the entries of `B` small and the
check in natural-number arithmetic, which the kernel performs with GMP.

The soundness theorem, `RankCertificate.le_rank_of_check`, needs Mathlib's `Matrix.rank` and
lives in the `MacauleanMathlib` package (the `MacauleanMathlib/` directory of this repository).

The kernel keeps every intermediate term of a declaration while checking it, so its memory grows
with the size of the computation. Large certificates are therefore checked in chunks of rows of
`B`, one declaration per chunk, and the chunks are combined by `checkRows_append` and
`check_of_checkRows`. `Cert.toLean` (in `RankCertificate.Client`) writes such chunked
checks.
-/

@[expose] public section

namespace RankCertificate

/-- A rank certificate: the minor `A[rows, cols]` and a matrix `inv` (by rows, with entries in
`[0, modulus)`) with `inv · A[rows, cols] ≡ 1 (mod modulus)`. -/
structure Cert where
  /-- Row indices of the minor. -/
  rows : List Nat
  /-- Column indices of the minor. -/
  cols : List Nat
  /-- The rows of the inverse of the minor, with entries in `[0, modulus)`. -/
  inv : List (List Nat)
  /-- The modulus `p`, usually a prime. -/
  modulus : Nat
  deriving Repr, BEq

/-- Dot product of two lists (truncating to the shorter one). -/
def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Check one row `r` of `B` against all the columns `cs` of the minor (reduced mod `p`),
starting at column index `j`: the products must be `1` on the diagonal (`i = j`) and `0`
elsewhere, mod `p`. -/
def checkRow (p : Nat) (r : List Nat) (i : Nat) : List (List Nat) → Nat → Bool
  | c :: cs, j => (dot r c % p == if i == j then 1 else 0) && checkRow p r i cs (j + 1)
  | [], _ => true

/-- Check all rows of `B` (starting at row index `i`) against the columns `cols` of the
minor. -/
def checkRows (p : Nat) (cols : List (List Nat)) : Nat → List (List Nat) → Bool
  | i, r :: rs => checkRow p r i cols 0 && checkRows p cols (i + 1) rs
  | _, [] => true

/-- The columns of the minor `A[rows, cols]`, reduced mod `p`. -/
def minorCols (A : Nat → Nat → Int) (p : Nat) (rows cols : List Nat) : List (List Nat) :=
  cols.map fun j => rows.map fun i => (A i j % p).toNat

/-- The shape conditions of a certificate for an `m × n` matrix. -/
def checkShape (m n : Nat) (c : Cert) : Bool :=
  2 ≤ c.modulus &&
  c.cols.length == c.rows.length &&
  c.inv.length == c.rows.length &&
  c.inv.all (fun r => r.length == c.rows.length) &&
  c.rows.all (· < m) && c.cols.all (· < n)

/-- Check a certificate for an `m × n` integer matrix `A`. -/
def check (A : Nat → Nat → Int) (m n : Nat) (c : Cert) : Bool :=
  checkShape m n c && checkRows c.modulus (minorCols A c.modulus c.rows c.cols) 0 c.inv

/-- The entry function of a matrix given by its rows (zero outside). -/
def ofRows (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD j 0

/-- Checks of consecutive chunks of rows combine. -/
theorem checkRows_append {p : Nat} {cols : List (List Nat)} {i j : Nat}
    {B₁ B₂ : List (List Nat)} (h₁ : checkRows p cols i B₁ = true)
    (h₂ : checkRows p cols j B₂ = true) (hj : i + B₁.length = j) :
    checkRows p cols i (B₁ ++ B₂) = true := by
  induction B₁ generalizing i with
  | nil => simpa [← hj] using h₂
  | cons r rs ih =>
    simp only [List.cons_append, checkRows, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 (by simp at hj; omega)⟩

/-- A certificate checks if its shape does and all its rows do. -/
theorem check_of_checkRows {A : Nat → Nat → Int} {m n : Nat} {c : Cert}
    (h₁ : checkShape m n c = true)
    (h₂ : checkRows c.modulus (minorCols A c.modulus c.rows c.cols) 0 c.inv = true) :
    check A m n c = true := by
  simp [check, h₁, h₂]

end RankCertificate

end
