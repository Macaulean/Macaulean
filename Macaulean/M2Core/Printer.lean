import M2Core.Parser

/-!
# Printing parse trees

A deterministic, fully parenthesized form used to compare trees.

* a token prints as its text (strings keep their quotes and escapes);
* `(op a)` is a prefix or postfix operator, `(op a b)` an infix one;
  the prefix and postfix operators are disjoint sets, so this is unambiguous;
* `(adj f x)` is juxtaposition and `(-> params body)` a function;
* `(paren x)`, `(brace x)`, `(bracket x)`, `(angle x)` are brackets, and the same
  without `x` when empty;
* `_` is an empty operand;
* keyword forms name their clauses, e.g. `(for i (from 1) (to 3) (do x))`;
* the only parentheses that are part of a word are the operator `(*)` and, after
  `symbol` and its relatives, `'(` and `')` (no word starts with `'`).

Positions are not printed.
-/

namespace M2Core

private def bracketName (left : Token) : String :=
  if left.text == "(" then "paren"
  else if left.text == "{" then "brace"
  else if left.text == "[" then "bracket"
  else "angle"

/-- A quoted bracket word is marked, to keep the parentheses balanced. -/
private def quotedWord (t : Token) : String :=
  if t.text == "(" || t.text == ")" then "'" ++ t.text else t.text

namespace ParseTree

/-- Output chunks are collected in reverse, so printing is linear. -/
private def emit : ParseTree → List String → List String
  | .token t, o => t.text :: o
  | .parentheses l c _, o => ")" :: c.emit (" " :: bracketName l :: "(" :: o)
  | .emptyParentheses l _, o => ")" :: bracketName l :: "(" :: o
  | .adjacent a b, o => ")" :: b.emit (" " :: a.emit ("(adj " :: o))
  | .arrow a _ b, o => ")" :: b.emit (" " :: a.emit ("(-> " :: o))
  | .quote k r, o | .globalQuote k r, o | .threadQuote k r, o | .localQuote k r, o =>
    ")" :: quotedWord r :: " " :: k.text :: "(" :: o
  | .unary k r, o => ")" :: r.emit (" " :: k.text :: "(" :: o)
  | .binary a k b, o => ")" :: b.emit (" " :: a.emit (" " :: k.text :: "(" :: o))
  | .postfix a k, o => ")" :: a.emit (" " :: k.text :: "(" :: o)
  | .ifThen _ p t, o => ")" :: t.emit (" " :: p.emit ("(if " :: o))
  | .ifThenElse _ p t e, o => ")" :: e.emit (" " :: t.emit (" " :: p.emit ("(if " :: o)))
  | .try_ _ p, o => ")" :: p.emit ("(try " :: o)
  | .tryThen _ p t, o => "))" :: t.emit (" (then " :: p.emit ("(try " :: o))
  | .tryThenElse _ p t e, o =>
    "))" :: e.emit (" (else " :: ")" :: t.emit (" (then " :: p.emit ("(try " :: o)))
  | .tryElse _ p e, o => "))" :: e.emit (" (else " :: p.emit ("(try " :: o))
  | .tryDo _ p v d, o =>
    "))" :: d.emit (" (do " :: ")" :: v.emit (" (except " :: p.emit ("(try " :: o)))
  | .tryThenDo _ p t v d, o =>
    "))" :: d.emit (" (do " :: ")" :: v.emit (" (except " ::
      ")" :: t.emit (" (then " :: p.emit ("(try " :: o))))
  | .catch_ _ p, o => ")" :: p.emit ("(catch " :: o)
  | .whileDo _ p d, o => "))" :: d.emit (" (do " :: p.emit ("(while " :: o))
  | .whileList _ p l, o => "))" :: l.emit (" (list " :: p.emit ("(while " :: o))
  | .whileListDo _ p l d, o =>
    "))" :: d.emit (" (do " :: ")" :: l.emit (" (list " :: p.emit ("(while " :: o)))
  | .for_ _ v i f t w l d, o =>
    let o := v.emit ("(for " :: o)
    let o := match i with | some x => ")" :: x.emit (" (in " :: o) | none => o
    let o := match f with | some x => ")" :: x.emit (" (from " :: o) | none => o
    let o := match t with | some x => ")" :: x.emit (" (to " :: o) | none => o
    let o := match w with | some x => ")" :: x.emit (" (when " :: o) | none => o
    let o := match l with | some x => ")" :: x.emit (" (list " :: o) | none => o
    let o := match d with | some x => ")" :: x.emit (" (do " :: o) | none => o
    ")" :: o
  | .new_ _ c p i, o =>
    let o := c.emit ("(new " :: o)
    let o := match p with | some x => ")" :: x.emit (" (of " :: o) | none => o
    let o := match i with | some x => ")" :: x.emit (" (from " :: o) | none => o
    ")" :: o
  | .dummy _, o => "_" :: o

/-- The parenthesized form of a tree. -/
def toSExpr (t : ParseTree) : String := String.join (t.emit []).reverse

instance : ToString ParseTree := ⟨toSExpr⟩

end ParseTree

/-- A statement as one line; a trailing `;` records that it was ended by one. -/
def Reader.Statement.toLine (s : Reader.Statement) : String :=
  if s.semicolon then s.tree.toSExpr ++ " ;" else s.tree.toSExpr

/-- One line per statement, then the error if there was one. -/
def UnitResult.render (r : UnitResult) : String :=
  let body := r.statements.map (·.toLine)
  let tail := match r.error with
    | some e => [s!"error {e.pos}: {e.message}"]
    | none => []
  String.join ((body ++ tail).map (· ++ "\n"))

end M2Core
