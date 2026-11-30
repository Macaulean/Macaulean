import Macaulean.Macaulay2
import Macaulean.RankCertificate.Basic
import MRDI.Basic

/-!
# Rank certificates from Macaulay2

The client side of the `rankCertificate` method of the Macaulean server: integer matrices are
sent to Macaulay2 as MRDI, and the reply is a `RankCertificate.Cert`.

Macaulay2 reduces the matrix mod `p = 2³¹ - 1`, finds a maximal invertible minor (by the column
and row rank profiles), and returns its inverse mod `p`. The certified rank is the rank of the
matrix mod `p`, which is at most its rank over `ℚ`; it is equal for all but finitely many `p`.

Certificates are meant to be written to Lean source once and checked by the kernel every time
the project is built, so that building does not need Macaulay2. `Cert.toLean` writes the
certificate together with its kernel check, split into chunks that bound the memory of each
declaration.
-/

open Lean

namespace RankCertificate

/-- An integer matrix, given by its rows, as exchanged with Macaulay2. -/
structure IntMatrix where
  rows : List (List Int)
  deriving Repr, BEq

/-- Matrices are stored in the Macaulean namespace as the list of their rows, with integer
entries stored as strings (the MRDI convention). -/
instance : MrdiType IntMatrix where
  mrdiType := .parameterized "Matrix" (.str "Int")
  decode? json := pure do
    let rows : List (List String) ← fromJson? json
    let rows ← rows.mapM fun r => r.mapM fun x =>
      match x.toInt? with
      | some z => .ok z
      | none => .error s!"expected an integer, got {x}"
    pure ⟨rows⟩
  encode A := pure <| toJson (A.rows.map (·.map toString))

/-- The reply of the `rankCertificate` method. -/
structure Reply where
  rows : List Nat
  cols : List Nat
  modulus : Nat
  inverse : Mrdi

instance : FromJson Reply where
  fromJson? json := do
    pure {
      rows := ← json.getObjValAs? (List Nat) "rows"
      cols := ← json.getObjValAs? (List Nat) "cols"
      modulus := ← json.getObjValAs? Nat "modulus"
      inverse := ← json.getObjValAs? Mrdi "inverse" }

end RankCertificate

open RankCertificate in
/-- Ask Macaulay2 for a rank certificate of the integer matrix with rows `A`. Its rank
(`c.rows.length`) is the rank of `A` mod `2³¹ - 1`. -/
def Macaulay2.rankCertificate (m2 : Macaulay2) (A : List (List Int)) : IO Cert := do
  let reply : Json ← runMrdiIO do
    let mrdi ← toMrdi (IntMatrix.mk A)
    m2.sendRequest "rankCertificate" [toJson mrdi]
  let .ok reply := fromJson? (α := Reply) reply
    | throw <| .userError s!"unexpected reply from Macaulay2: {reply}"
  let .ok inv ← runMrdiIO (fromMrdi? (α := IntMatrix) reply.inverse)
    | throw <| .userError "could not decode the inverse"
  pure ⟨reply.rows, reply.cols, inv.rows.map (·.map Int.toNat), reply.modulus⟩

namespace RankCertificate

/-- The default number of multiply-adds the kernel performs per declaration when checking a
certificate written by `Cert.toLean`. The kernel keeps every intermediate term of a
declaration, so this bounds its memory use (about 15 KB per multiply-add). -/
def defaultChunkBudget : Nat := 150000

/-- Lean source for a certificate `<name>Cert` for the matrix `A` (a Lean term of type
`Nat → Nat → Int`) with `m` rows and `n` columns (Lean terms of type `Nat`), and its kernel
check `<name>Check : RankCertificate.check A m n <name>Cert = true`.

The rows of the inverse are split into chunks `<name>Inv<k>` of about `chunkBudget`
multiply-adds each, every one checked by `decide +kernel` in its own declaration
`<name>Check<k>`; `checkRows_append` combines them. The source is meant to be placed in a
`section` or `namespace` of a file that imports `Macaulean.RankCertificate.Basic` and defines
`A`; it needs `set_option maxRecDepth 100000` for large certificates. -/
def Cert.toLean (c : Cert) (name A m n : String) (chunkBudget := defaultChunkBudget) :
    String := Id.run do
  let showList {α} [ToString α] (l : List α) := "[" ++ ", ".intercalate (l.map toString) ++ "]"
  let k := c.rows.length
  let size := max 1 (chunkBudget / max 1 (k * k))
  let chunks := (List.range ((k + size - 1) / size)).map fun q =>
    (q * size, (c.inv.drop (q * size)).take size)
  let chunks := if chunks.isEmpty then [(0, [])] else chunks
  let mut src := ""
  for ((start, rows), q) in chunks.zipIdx do
    src := src ++ s!"/-- Rows {start} to {start + rows.length - 1} of the inverse in `{name}Cert`. -/
def {name}Inv{q} : List (List Nat) :=
  {showList (rows.map showList)}

"
  -- `Inv0 ++ (Inv1 ++ (⋯))`, nested to the right like the chain of `checkRows_append`s below
  -- (`++` associates to the left, and a mismatch makes the elaborator evaluate the appends)
  let invTerm := (List.range chunks.length).foldr (init := "") fun q acc =>
    if q + 1 = chunks.length then s!"{name}Inv{q}" else s!"{name}Inv{q} ++ ({acc})"
  src := src ++ s!"/-- The rank certificate `{name}Cert` (rank {k}). -/
def {name}Cert : RankCertificate.Cert where
  rows := {showList c.rows}
  cols := {showList c.cols}
  inv := {invTerm}
  modulus := {c.modulus}
"
  for ((start, _), q) in chunks.zipIdx do
    src := src ++ s!"
/-- The kernel checks the rows of `{name}Inv{q}`. -/
theorem {name}Check{q} : RankCertificate.checkRows {name}Cert.modulus
    (RankCertificate.minorCols ({A}) {name}Cert.modulus
      {name}Cert.rows {name}Cert.cols)
    {start} {name}Inv{q} = true := by
  decide +kernel
"
  -- `checkRows_append (Check0) (checkRows_append (Check1) (⋯) rfl) rfl`
  let combined := (List.range chunks.length).foldr (init := "") fun q acc =>
    if q + 1 = chunks.length then s!"{name}Check{q}"
    else s!"(RankCertificate.checkRows_append {name}Check{q}\n      {acc} rfl)"
  src := src ++ s!"
/-- The kernel checks the certificate. -/
theorem {name}Check : RankCertificate.check ({A}) ({m})
    ({n}) {name}Cert = true :=
  RankCertificate.check_of_checkRows (by decide +kernel)
    {combined}
"
  return src

end RankCertificate
