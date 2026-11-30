import MacauleanMathlib

open RankCertificate

/-- `[[1, 2, 3], [2, 4, 6], [0, 1, -1]]` has rank at least `2` over `ℚ`: the minor on rows
`0, 2` and columns `0, 1` has inverse `[[1, -2], [0, 1]]`, here mod `7`. -/
example : 2 ≤ ((toMatrix (ofRows [[1, 2, 3], [2, 4, 6], [0, 1, -1]]) 3 3).map
    (Int.cast : ℤ → ℚ)).rank :=
  le_rank_of_check (c := ⟨[0, 2], [0, 1], [[1, 5], [0, 1]], 7⟩) (by decide +kernel)
