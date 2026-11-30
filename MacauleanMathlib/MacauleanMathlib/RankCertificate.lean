module

public import Macaulean.RankCertificate.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Soundness of rank certificates

If `RankCertificate.check A m n c = true` (proved by `decide +kernel`), the `m × n` integer matrix
`A` has rank at least `c.rows.length` over every field of characteristic zero
(`RankCertificate.le_rank_of_check`).

The certificate gives a matrix `B` with `B · M ≡ 1 (mod p)` for the minor `M = A[rows, cols]`.
Taking determinants, `det M` is a unit mod `p`, so it is a nonzero integer, and a nonzero
`k × k` minor forces rank `≥ k`.
-/

@[expose] public section

namespace RankCertificate

/-- The `m × n` matrix with entries `A i j`. -/
def toMatrix (A : Nat → Nat → Int) (m n : Nat) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => A i j

/-- A nonzero `k × k` minor forces rank `≥ k`. -/
theorem le_rank_of_det_submatrix_ne_zero {K ι κ : Type*} [Field K] [Fintype κ]
    {A : Matrix ι κ K} {k : ℕ} (f : Fin k → ι) (g : Fin k → κ) (h : (A.submatrix f g).det ≠ 0) :
    k ≤ A.rank := by
  classical
  have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit)
  rw [Fintype.card_fin] at this
  exact this ▸ Matrix.rank_submatrix_le A f g

theorem dot_eq_sum {k : Nat} (u v : List Nat) (hu : u.length = k) (hv : v.length = k) :
    dot u v = ∑ t : Fin k, u.getD t 0 * v.getD t 0 := by
  induction k generalizing u v with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hu
    simp [dot]
  | succ k ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hu
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
    rw [dot, ih as bs hu hv, Fin.sum_univ_succ]
    simp

theorem checkRow_spec {p : Nat} {r : List Nat} {i : Nat} :
    ∀ (cs : List (List Nat)) (j : Nat), checkRow p r i cs j = true →
      ∀ t : Fin cs.length, dot r cs[t] % p = if i = j + t then 1 else 0
  | [], _, _, t => t.elim0
  | c :: cs, j, h, t => by
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
    refine Fin.cases ?_ (fun t => ?_) t
    · simpa using h.1
    · have := checkRow_spec cs (j + 1) h.2 t
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem checkRows_spec {p : Nat} {cols : List (List Nat)} :
    ∀ (B : List (List Nat)) (i : Nat), checkRows p cols i B = true →
      ∀ (s : Fin B.length) (t : Fin cols.length),
        dot B[s] cols[t] % p = if i + s = t then 1 else 0
  | [], _, _, s => s.elim0
  | r :: rs, i, h, s => by
    simp only [checkRows, Bool.and_eq_true] at h
    refine Fin.cases (fun t => ?_) (fun s t => ?_) s
    · simpa using checkRow_spec cols 0 h.1 t
    · have := checkRows_spec rs (i + 1) h.2 s t
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- Reducing mod `p` commutes with the cast to `ZMod p`. -/
theorem cast_toNat_emod {p : Nat} (hp : p ≠ 0) (a : Int) :
    (((a % p).toNat : Nat) : ZMod p) = (a : ZMod p) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp)),
    ZMod.intCast_mod]

/-- **Soundness of rank certificates.** If `check A m n c` holds, the `k × k` minor of `A`
selected by the certificate has nonzero determinant, so `A` has rank `≥ k` over any field of
characteristic zero, where `k` is the number of rows in the certificate. -/
theorem le_rank_of_check {K : Type*} [Field K] [CharZero K] {A : Nat → Nat → Int} {m n : Nat}
    {c : Cert} (h : check A m n c = true) :
    c.rows.length ≤ ((toMatrix A m n).map (Int.cast : ℤ → K)).rank := by
  simp only [check, checkShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hcols⟩, hinv⟩, hinvRows⟩, hrows⟩, hcolsLt⟩, hcheck⟩ := h
  set p := c.modulus
  have : Fact (1 < p) := ⟨hp⟩
  set k := c.rows.length
  -- the row and column selections of the minor
  let f : Fin k → Fin m := fun s => ⟨c.rows[s], hrows _ (List.getElem_mem _)⟩
  let g : Fin k → Fin n := fun t =>
    ⟨c.cols[t.cast hcols.symm], hcolsLt _ (List.getElem_mem _)⟩
  let M : Matrix (Fin k) (Fin k) ℤ := (toMatrix A m n).submatrix f g
  -- the certificate matrix `B`, over `ZMod p`
  let B : Matrix (Fin k) (Fin k) (ZMod p) :=
    Matrix.of fun s t => ((c.inv.getD s []).getD t 0 : ℕ)
  -- `B · M = 1` over `ZMod p`
  have hBM : B * (Int.castRingHom (ZMod p)).mapMatrix M = 1 := by
    ext s t
    have hs : (s : Nat) < c.inv.length := by simp [hinv, k]
    have ht : (t : Nat) < (minorCols A p c.rows c.cols).length := by simp [minorCols, hcols, k]
    have h1 := checkRows_spec _ 0 hcheck ⟨s, hs⟩ ⟨t, ht⟩
    rw [dot_eq_sum (k := k) _ _ (by simp [hinvRows _ (List.getElem_mem _)])
      (by simp [minorCols, k])] at h1
    have h2 := congrArg (Nat.cast : ℕ → ZMod p) h1
    rw [ZMod.natCast_mod] at h2
    push_cast at h2
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, toMatrix, Matrix.of_apply, Matrix.one_apply, B, M, f, g]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (h2.trans ?_)
    · have hu : (u : Nat) < c.rows.length := u.isLt
      simp [minorCols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
        List.getElem?_eq_getElem hu, cast_toNat_emod (show p ≠ 0 by omega)]
    · simp [Fin.ext_iff]
  -- hence `det M` is a unit mod `p`, so it is nonzero
  have hdetM : M.det ≠ 0 := by
    intro h0
    have h3 := congrArg Matrix.det hBM
    rw [Matrix.det_mul, ← RingHom.map_det, h0, map_zero, mul_zero, Matrix.det_one] at h3
    exact zero_ne_one h3
  have hdet : (((toMatrix A m n).map (Int.cast : ℤ → K)).submatrix f g).det ≠ 0 := by
    rw [show ((toMatrix A m n).map (Int.cast : ℤ → K)).submatrix f g
        = (Int.castRingHom K).mapMatrix M from rfl, ← RingHom.map_det]
    simpa using hdetM
  exact le_rank_of_det_submatrix_ne_zero f g hdet

/-- A certificate of rank `m` for an `m × n` matrix: the rows of `A` are linearly independent
over any field of characteristic zero. -/
theorem rank_eq_of_check {K : Type*} [Field K] [CharZero K] {A : Nat → Nat → Int} {m n : Nat}
    {c : Cert} (h : check A m n c = true) (hm : c.rows.length = m) :
    ((toMatrix A m n).map (Int.cast : ℤ → K)).rank = m :=
  le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin m))
    (hm ▸ le_rank_of_check (K := K) h :)

end RankCertificate

end
