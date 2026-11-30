import RankCertificate.Basic
import RankCertificate.Client

/-!
# Rank certificates

Lower bounds on the ranks of explicit integer matrices, computed by Macaulay2 and checked by the
Lean kernel.

* `RankCertificate.Basic`: certificates (`RankCertificate.Cert`) and the computable
  checker `RankCertificate.check`, to be run by `decide +kernel`. It imports nothing, and the
  `RankCertificate` library is not precompiled, so files of generated certificates stay cheap to
  import and do not pull in the rest of Macaulean.
* `RankCertificate.Client`: `Macaulay2.rankCertificate`, which asks the Macaulean
  server for a certificate, and `RankCertificate.Cert.toLean`, which writes a certificate and its
  chunked kernel check as Lean source.
* The `MacauleanMathlib` package (`MacauleanMathlib/` in this repository) proves soundness:
  `RankCertificate.le_rank_of_check` turns `check A m n c = true` into
  `c.rows.length ≤ rank A` over any field of characteristic zero, and
  `RankCertificate.le_rank_of_check_of_charP` over any field whose characteristic divides the
  modulus.
-/
