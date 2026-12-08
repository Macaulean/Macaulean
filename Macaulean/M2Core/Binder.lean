import M2Core.Dictionary
import M2Core.Words

/-!
# The binder (`d/binding.d`)

`bind` walks a parse tree in the order of `bind` in `d/binding.d`, creating
symbols as it goes, and returns the tree with every identifier and operator token
annotated with its symbol and starting dictionary. The order matters: it fixes
frame slots, and `x := x` refers to the new `x`.

As in `d/`, an error does not stop the walk; all messages are collected, and the
symbols made before and after an error stay in the dictionaries.
-/

namespace M2Core

structure BindState where
  dicts : DictState
  /-- the name of the source unit, for symbol positions -/
  file : String := ""
  -- both reversed
  errors : List ParseError := []
  warnings : List ParseError := []

abbrev BindM := StateM BindState

private def reportError (pos : Pos) (message : String) : BindM Unit :=
  modify fun s => { s with errors := ⟨.bind, pos, message⟩ :: s.errors }

private def warn (pos : Pos) (message : String) : BindM Unit :=
  modify fun s => { s with warnings := ⟨.bind, pos, message⟩ :: s.warnings }

private def getDicts : BindM DictState := return (← get).dicts

private def newScope (outer : DictId) : BindM DictId := do
  let s ← get
  let (d, dicts) := s.dicts.newLocalDictionary outer
  set { s with dicts }
  return d

private def annotate (t : Token) (sym : SymRef) (dict : DictId) : Token :=
  { t with ann := some { sym := some sym, dict } }

/-- Record the dictionary of the scope that the construct of `t` opens. -/
private def annotateScope (t : Token) (newDict : DictId) : Token :=
  { t with ann := some { (t.ann.getD {}) with newDict := some newDict } }

/-- `makeSymbol(t)` -/
private def define (t : Token) (dict : DictId) (thread : Bool := false) : BindM Token := do
  let s ← get
  let (info, dicts) := s.dicts.makeSymbol t.text (some (s.file, t.pos)) dict thread
  set { s with dicts }
  return annotate t info.ref dict

/-- Literal tokens are not looked up. -/
private def isIdentifier (t : Token) : Bool := t.kind == .word

/-- `lookup(t, forcedef, thread)`. With `forcedef`, an unknown name becomes a new
global in the first dictionary of `dictionaryPath`. -/
private def lookupToken (t : Token) (dict : DictId) (forcedef : Bool := true)
    (thread : Bool := false) : BindM Token := do
  let dicts ← getDicts
  match dicts.lookupFrom (nameKey t.text) dict with
  | some info =>
    if info.flagLookup then reportError t.pos "flagged symbol encountered"
    if thread && !info.ref.thread then
      reportError t.pos "symbol already present, but not thread local"
    return annotate t info.ref dict
  | none =>
    if forcedef then define t dicts.globalDict thread
    else
      reportError t.pos s!"undefined symbol {t.text}"
      return t

/-- `bind` of a token: only identifiers are bound. -/
private def bindToken (t : Token) (dict : DictId) : BindM Token :=
  if isIdentifier t then lookupToken t dict else return t

/-- `bindop`: an operator must exist. -/
private def bindOp (t : Token) (dict : DictId) : BindM Token :=
  lookupToken t dict (forcedef := false)

/-- `bindTokenLocally`: `:=` always makes a new symbol. -/
private def bindLocally (t : Token) (dict : DictId) : BindM Token := do
  let dicts ← getDicts
  if let some info := dicts.lookupFrom (nameKey t.text) dict then
    if (dicts.dict dict).frameID == info.ref.frameID then
      warn t.pos s!"local declaration of {t.text} shields variable with same name"
  define t dict

private def bindTarget (t : Token) (dict : DictId) (colon : Bool) : BindM Token :=
  if colon then bindLocally t dict else bindToken t dict

/-- A formal parameter of a function (`bindFormalParm`). -/
private def bindFormalParm (e : ParseTree) (dict : DictId) : BindM ParseTree :=
  match e with
  | .token t =>
    if isIdentifier t then return .token (← define t dict)
    else do
      reportError t.pos "expected symbol"
      return e
  | _ => do
    reportError e.pos "syntax error: expected function parameter"
    return e

/-- The comma list inside the parentheses of a parameter list. -/
private def bindFormalParmList (e : ParseTree) (dict : DictId) : BindM ParseTree :=
  match e with
  | .binary lhs op rhs =>
    if op.is "," then do
      let lhs ← bindFormalParmList lhs dict
      let op ← bindOp op dict
      if let .token t := rhs then
        if ((← getDicts).lookupHere (nameKey t.text) dict).isSome then
          reportError t.pos s!"duplicate symbol in parameter list: {t.text}"
      return .binary lhs op (← bindFormalParm rhs dict)
    else do
      reportError e.pos "syntax error: expected function parameter list"
      return e
  | _ => bindFormalParm e dict

/-- The left side of `->`. -/
private def bindParms (e : ParseTree) (dict : DictId) : BindM ParseTree :=
  match e with
  | .token _ => bindFormalParm e dict
  | .parentheses l c r => return .parentheses l (← bindFormalParmList c dict) r
  | .emptyParentheses .. => return e
  | _ => do
    reportError e.pos "expected parenthesized argument list or symbol"
    return e

/-- The variable of `for` and `except`. -/
private def bindSingleParm (e : ParseTree) (dict : DictId) : BindM ParseTree :=
  match e with
  | .token t =>
    if isIdentifier t then return .token (← define t dict)
    else do
      reportError t.pos "expected symbol"
      return e
  | _ => do
    reportError e.pos "expected symbol"
    return e

private def isNameToken : ParseTree → Bool
  | .token t => isIdentifier t
  | _ => false

/-- The name of the operator a token was bound to (a synonym keeps the original
name, so it inherits what the operator allows). -/
private def operName (t : Token) : String :=
  ((t.ann.bind (·.sym)).map (·.name)).getD t.text

/-- How `bindTree` is being used. `d/` has separate functions for the comma
list inside a bracket on the left of `=` or `:=` (`bindParallelAssignmentList`)
and for its items; here they are modes, because they fall back to `bind` on the
same tree. -/
inductive BindMode where
  | expr
  | parallelList (colon : Bool)
  | parallelItem (colon : Bool)

private def BindMode.list : BindMode → Option Bool
  | .parallelList colon => some colon
  | _ => none

mutual

/-- `bind` of `d/binding.d`. -/
def bindTree : ParseTree → DictId → BindMode → BindM ParseTree
  | .token t, d, mode =>
    match mode with
    | .expr => return .token (← bindToken t d)
    | .parallelList colon | .parallelItem colon => do
      if isIdentifier t then return .token (← bindTarget t d colon)
      else
        reportError t.pos "syntax error: parallel assignment expected symbol"
        return .token t
  | .parentheses l c r, d, _ => return .parentheses l (← bindTree c d .expr) r
  | e@(.emptyParentheses ..), _, _ => return e
  | e@(.dummy _), _, _ => return e
  | .adjacent a b, d, _ => return .adjacent (← bindTree a d .expr) (← bindTree b d .expr)
  | .binary lhs op rhs, d, mode => do
    if let some colon := mode.list then
      if op.is "," then
        let lhs ← bindTree lhs d mode
        let op ← bindOp op d
        return .binary lhs op (← bindTree rhs d (.parallelItem colon))
    if op.is "=" || op.is ":=" then
      let colon := op.is ":="
      let op ← bindOp op d
      let (lhs, check) ← bindAssignLhs lhs op colon d
      match check with
      -- the left side is rejected outright and the right side is not bound
      | none => return .binary lhs op rhs
      | some message =>
        let rhs ← bindTree rhs d .expr
        if let some message := message then reportError op.pos message
        return .binary lhs op rhs
    else if op.is "." || op.is ".?" then
      let lhs ← bindTree lhs d .expr
      let op ← bindOp op d
      let rhs' ← bindTree rhs (← getDicts).globalDict .expr
      if !isNameToken rhs then reportError op.pos s!"expected a symbol to right of '{op.text}'"
      return .binary lhs op rhs'
    else
      let lhs ← bindTree lhs d .expr
      let op ← bindOp op d
      return .binary lhs op (← bindTree rhs d .expr)
  | .unary op rhs, d, mode => do
    if let some colon := mode.list then
      if op.is "," then
        let op ← bindOp op d
        return .unary op (← bindTree rhs d (.parallelItem colon))
    let op ← bindOp op d
    return .unary op (← bindTree rhs d .expr)
  | .arrow lhs op rhs, d, _ => do
    let scope ← newScope d
    let lhs ← bindParms lhs scope
    let rhs ← bindTree rhs scope .expr
    return .arrow lhs (annotateScope op scope) rhs
  | .quote k r, d, _ => do
    let k ← bindToken k d
    return .quote k (← bindToken r d)
  | .globalQuote k r, d, _ => do
    let k ← bindToken k d
    return .globalQuote k (← bindToken r (← getDicts).globalDict)
  | .threadQuote k r, d, _ => do
    let k ← bindToken k d
    return .threadQuote k (← lookupToken r (← getDicts).globalDict (thread := true))
  | .localQuote k r, d, _ => do
    let k ← bindToken k d
    -- `local x` reuses `x` if this very dictionary has it
    match (← getDicts).lookupHere (nameKey r.text) d with
    | some info => return .localQuote k (annotate r info.ref d)
    | none => return .localQuote k (← define r d)
  | .postfix lhs op, d, _ => do
    let lhs ← bindTree lhs d .expr
    return .postfix lhs (← bindOp op d)
  | .ifThen k p t, d, _ => return .ifThen k (← bindTree p d .expr) (← bindTree t d .expr)
  | .ifThenElse k p t f, d, _ =>
    return .ifThenElse k (← bindTree p d .expr) (← bindTree t d .expr) (← bindTree f d .expr)
  | .whileDo k p b, d, _ => return .whileDo k (← bindTree p d .expr) (← bindTree b d .expr)
  | .whileList k p l, d, _ => return .whileList k (← bindTree p d .expr) (← bindTree l d .expr)
  | .whileListDo k p l b, d, _ =>
    return .whileListDo k (← bindTree p d .expr) (← bindTree l d .expr) (← bindTree b d .expr)
  | .for_ k v inC fromC toC whenC listC doC, d, _ => do
    let inC ← bindOption inC d
    let fromC ← bindOption fromC d
    let toC ← bindOption toC d
    let scope ← newScope d
    let v ← bindSingleParm v scope
    let whenC ← bindOption whenC scope
    let listC ← bindOption listC scope
    let doC ← bindOption doC scope
    return .for_ (annotateScope k scope) v inC fromC toC whenC listC doC
  | .new_ k c p i, d, _ => do
    let c ← bindTree c d .expr
    let p ← bindOption p d
    return .new_ k c p (← bindOption i d)
  | .try_ k p, d, _ => return .try_ k (← bindTree p d .expr)
  | .tryThen k p s, d, _ => return .tryThen k (← bindTree p d .expr) (← bindTree s d .expr)
  | .tryThenElse k p s a, d, _ =>
    return .tryThenElse k (← bindTree p d .expr) (← bindTree s d .expr) (← bindTree a d .expr)
  | .tryElse k p a, d, _ => return .tryElse k (← bindTree p d .expr) (← bindTree a d .expr)
  | .tryDo k p v b, d, _ => do
    let p ← bindTree p d .expr
    let scope ← newScope d
    let v ← bindSingleParm v scope
    return .tryDo (annotateScope k scope) p v (← bindTree b scope .expr)
  | .tryThenDo k p s v b, d, _ => do
    let p ← bindTree p d .expr
    let s ← bindTree s d .expr
    let scope ← newScope d
    let v ← bindSingleParm v scope
    return .tryThenDo (annotateScope k scope) p s v (← bindTree b scope .expr)
  | .catch_ k p, d, _ => return .catch_ k (← bindTree p d .expr)

def bindOption : Option ParseTree → DictId → BindM (Option ParseTree)
  | none, _ => return none
  | some t, d => return some (← bindTree t d .expr)

/-- The left side of an assignment (`bindassignment`). The second component is
`none` if the assignment is rejected without looking at the right side, and
otherwise the message, if any, to report after binding the right side. `op` is
the bound `=` or `:=`. -/
def bindAssignLhs : ParseTree → Token → Bool → DictId →
    BindM (ParseTree × Option (Option String))
  | .parentheses l c r, _, colon, d =>
    return (.parentheses l (← bindTree c d (.parallelList colon)) r, some none)
  | e@(.emptyParentheses ..), _, _, _ => return (e, some none)
  | .token t, op, colon, d => do
    if !isIdentifier t then
      reportError op.pos s!"expected a symbol to left of '{operName op}'"
      return (.token t, none)
    else
      return (.token (← bindTarget t d colon), some none)
  | .adjacent a b, _, _, d =>
    return (.adjacent (← bindTree a d .expr) (← bindTree b d .expr), some none)
  | .unary o r, _, colon, d => do
    let o ← bindOp o d
    let r ← bindTree r d .expr
    let what := if colon then "method" else "value"
    let check := if opsWithUnaryMethod.contains (operName o) then none
      else some s!"can't assign a {what} for this unary operator"
    return (.unary o r, some check)
  | .postfix l o, _, colon, d => do
    let l ← bindTree l d .expr
    let o ← bindOp o d
    let what := if colon then "method" else "value"
    let check := if opsWithPostfixMethod.contains (operName o) then none
      else some s!"can't assign a {what} for this postfix operator"
    return (.postfix l o, some check)
  | .binary a o b, _, colon, d => do
    let a ← bindTree a d .expr
    let o ← bindOp o d
    let globalDict := (← getDicts).globalDict
    let bDict := if o.is "." then globalDict else d
    let b' ← bindTree b bDict .expr
    let hasMethod := opsWithBinaryMethod.contains (operName o)
    let check :=
      if colon then
        if hasMethod then none else some "can't assign a method for this binary operator"
      else if !(o.is "." || o.is "#" || hasMethod) then
        some "can't assign a value for this binary operator"
      else if o.is "." && !isNameToken b then some "expected a symbol to right of '.'"
      else none
    return (.binary a o b', some check)
  | .new_ k c p i, op, colon, d => do
    if colon then
      let c ← bindTree c d .expr
      let p ← bindOption p d
      return (.new_ k c p (← bindOption i d), some none)
    else
      reportError op.pos "left hand side of assignment inappropriate"
      return (.new_ k c p i, none)
  | e, op, _, _ => do
    reportError op.pos "left hand side of assignment inappropriate"
    return (e, none)

end

end M2Core
