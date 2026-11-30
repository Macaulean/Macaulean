import Macaulean.RankCertificate

open RankCertificate

/-! ### The checker, without Macaulay2 -/

/-- A `3 × 3` integer matrix of rank `2`. -/
def rankTestMatrix : List (List Int) := [[1, 2, 3], [2, 4, 6], [0, 1, -1]]

/-- A certificate for rank `2`: the minor on rows `0, 2` and columns `0, 1` is
`[[1, 2], [0, 1]]`, with inverse `[[1, -2], [0, 1]]`, here mod `7`. -/
def rankTestCert : Cert := ⟨[0, 2], [0, 1], [[1, 5], [0, 1]], 7⟩

example : check (ofRows rankTestMatrix) 3 3 rankTestCert = true := by decide +kernel

/-- A wrong inverse is rejected. -/
example : check (ofRows rankTestMatrix) 3 3 { rankTestCert with inv := [[1, 4], [0, 1]] } =
    false := by decide +kernel

/-- So is a minor that is out of bounds. -/
example : check (ofRows rankTestMatrix) 2 3 rankTestCert = false := by decide +kernel

/-! ### Certificates from Macaulay2 -/

-- `Macaulay2.sendRequest` logs a trace message, which is dropped; the test fails by throwing.
#guard_msgs (drop info) in
#eval show IO Unit from do
  let c ← (← globalM2Server).rankCertificate rankTestMatrix
  unless c.rows.length == 2 && check (ofRows rankTestMatrix) 3 3 c do
    throw <| .userError s!"unexpected certificate: {repr c}"

/-! ### Writing certificates as Lean source -/

/--
info: /-- Rows 0 to 1 of the inverse in `exCert`. -/
def exInv0 : List (List Nat) :=
  [[1, 5], [0, 1]]

/-- The rank certificate `exCert` (rank 2). -/
def exCert : RankCertificate.Cert where
  rows := [0, 2]
  cols := [0, 1]
  inv := exInv0
  modulus := 7

/-- The kernel checks the rows of `exInv0`. -/
theorem exCheck0 : RankCertificate.checkRows exCert.modulus
    (RankCertificate.minorCols (RankCertificate.ofRows rankTestMatrix) exCert.modulus
      exCert.rows exCert.cols)
    0 exInv0 = true := by
  decide +kernel

/-- The kernel checks the certificate. -/
theorem exCheck : RankCertificate.check (RankCertificate.ofRows rankTestMatrix) (3)
    (3) exCert = true :=
  RankCertificate.check_of_checkRows (by decide +kernel)
    exCheck0
-/
#guard_msgs in
#eval IO.print (rankTestCert.toLean "ex" "RankCertificate.ofRows rankTestMatrix" "3" "3")

namespace Generated

/-! The generated source above, compiled: a certificate split into two chunks. -/

/-- Rows 0 to 0 of the inverse in `exCert`. -/
def exInv0 : List (List Nat) := [[1, 5]]

/-- Rows 1 to 1 of the inverse in `exCert`. -/
def exInv1 : List (List Nat) := [[0, 1]]

def exCert : RankCertificate.Cert where
  rows := [0, 2]
  cols := [0, 1]
  inv := exInv0 ++ (exInv1)
  modulus := 7

theorem exCheck0 : RankCertificate.checkRows exCert.modulus
    (RankCertificate.minorCols (RankCertificate.ofRows rankTestMatrix) exCert.modulus
      exCert.rows exCert.cols)
    0 exInv0 = true := by
  decide +kernel

theorem exCheck1 : RankCertificate.checkRows exCert.modulus
    (RankCertificate.minorCols (RankCertificate.ofRows rankTestMatrix) exCert.modulus
      exCert.rows exCert.cols)
    1 exInv1 = true := by
  decide +kernel

theorem exCheck : RankCertificate.check (RankCertificate.ofRows rankTestMatrix) (3)
    (3) exCert = true :=
  RankCertificate.check_of_checkRows (by decide +kernel)
    (RankCertificate.checkRows_append exCheck0
      exCheck1 rfl)

end Generated
