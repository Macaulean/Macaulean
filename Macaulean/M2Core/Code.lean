import M2Core.Literals

/-!
# The executable tree (`Code` in `d/parse.d`)

One constructor per member of the `Code` union, as `d/convertr.d` builds it.
Differences:

* `d/` has one `nullCode` value used both for "no such clause" and for null; so do
  we (`Code.null`).
* The function pointers of `ternaryCode` and `multaryCode` are the enumerations
  `TernaryOp` and `MultaryOp`.
* `evaluatedCode` only exists at run time (augmented assignment); the evaluator
  adds it if it needs it.
* Every node carries the `Span` of its source tree; `pos.focus` is the position
  M2 reports. A `function` also carries the name of its source file.
-/

namespace M2Core

/-- `AssignElemFun`, `UnaryInstallValueFun`, … (`d/convertr.d`). -/
inductive TernaryOp where
  | assignElem          -- `X#k = v`, `X.s = v`
  | unaryInstallValue   -- `- X = v`, `X! = v`
  | unaryInstallMethod  -- `- T := f`, `T! := f`
  | assignNewOf         -- `new T of U := f`
  | assignNewFrom       -- `new T from V := f`
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MultaryOp where
  | installValue        -- `X + Y = v`
  | installMethod       -- `X + Y := f`
  | assignNewOfFrom     -- `new T of U from V := f`
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The operator name the disassembler prints. -/
def TernaryOp.name : TernaryOp → String
  | .assignElem | .unaryInstallValue => "="
  | .unaryInstallMethod => ":="
  | .assignNewOf => "NewOfMethod"
  | .assignNewFrom => "NewFromMethod"

def MultaryOp.name : MultaryOp → String
  | .installValue => "="
  | .installMethod => ":="
  | .assignNewOfFrom => "NewOfFromMethod"

/-- `functionDescription` -/
structure FunctionDesc where
  frameID : Nat
  framesize : Nat
  numparms : Nat
  /-- whether the one parameter receives all the arguments -/
  restargs : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Code where
  | null
  | realLit (value : RealLit) (pos : Span)
  | integer (value : Nat) (pos : Span)
  | string (value : ByteArray) (pos : Span)
  -- variables
  | globalRef (sym : SymRef) (pos : Span)
  | threadRef (sym : SymRef) (pos : Span)
  | localRef (depth index : Nat) (pos : Span)
  | globalAssign (sym : SymRef) (rhs : Code) (pos : Span)
  | localAssign (depth index : Nat) (rhs : Code) (pos : Span)
  | globalSymbol (sym : SymRef) (pos : Span)
  | threadSymbol (sym : SymRef) (pos : Span)
  | localSymbol (depth : Nat) (sym : SymRef) (pos : Span)
  | parallelAssign (colon : Bool) (lhs : List Code) (rhs : Code) (pos : Span)
  | augmentedAssign (oper : SymRef) (lhs rhs : Code) (pos : Span)
  -- operators
  | unary (oper : SymRef) (rhs : Code) (pos : Span)
  | binary (oper : SymRef) (lhs rhs : Code) (pos : Span)
  | ternary (op : TernaryOp) (a b c : Code) (pos : Span)
  | multary (op : MultaryOp) (args : List Code) (pos : Span)
  | adjacent (lhs rhs : Code) (pos : Span)
  -- constructors of collections, and `;`
  | sequence (items : List Code) (pos : Span)
  | list (items : List Code) (pos : Span)
  | array (items : List Code) (pos : Span)
  | angleBarList (items : List Code) (pos : Span)
  | semi (items : List Code) (pos : Span)
  -- `new`
  | new_ (newClass : Code) (pos : Span)
  | newFrom (newClass fromClause : Code) (pos : Span)
  | newOf (newClass ofClause : Code) (pos : Span)
  | newOfFrom (newClass ofClause fromClause : Code) (pos : Span)
  -- control
  | ifThen (predicate thenClause elseClause : Code) (pos : Span)
  | whileDo (predicate doClause : Code) (pos : Span)
  | whileList (predicate listClause : Code) (pos : Span)
  | whileListDo (predicate listClause doClause : Code) (pos : Span)
  | forLoop (inClause fromClause toClause whenClause listClause doClause : Code)
      (frameID framesize : Nat) (pos : Span)
  /-- `frameID` and `framesize` are 0 unless there is an `except` clause -/
  | tryCode (code thenClause elseClause doClause : Code) (frameID framesize : Nat) (pos : Span)
  | catchCode (code : Code) (pos : Span)
  | function (body : Code) (desc : FunctionDesc) (file : String) (pos : Span)
  /-- an error found by `convert`, reported when evaluated -/
  | error (message : String) (pos : Span)
  deriving Inhabited

end M2Core
