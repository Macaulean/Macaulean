/-!
# M2Core syntax: positions, tokens and parse trees

`ParseTree` mirrors the `ParseTree` union of `d/parse.d`, constructor for
constructor. Source references are to the Macaulay2 1.26.06 `d/` directory.
-/

namespace M2Core

/-- A source position. Lines count from 1. Columns count **bytes** from 0, and a
tab advances to the next multiple of 8 (`d/stdiop.d`, `getc`). -/
structure Pos where
  line : Nat
  col : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Pos := ⟨fun p => s!"{p.line}:{p.col}"⟩

/-- The three positions `d/` keeps for a tree: where it begins, where it ends, and
the *focus* used in error messages. -/
structure Span where
  start : Pos
  stop : Pos
  focus : Pos
  deriving Repr, BEq, Inhabited

/-- The prefix ("unary") handler of a word (`parsefuns.unary` in `d/parse.d`). -/
inductive PrefixKind where
  | atom        -- defaultunary
  | error       -- errorunary
  | unary       -- unaryop
  | nunary      -- nunaryop: the operand may be empty
  | nnunary     -- nnunaryop: the leading comma
  | paren (close : String) -- unaryparen
  | while_ | for_ | if_ | try_ | catch_ | new_
  | symbol_ | global_ | threadLocal_ | local_
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The infix ("binary") handler of a word (`parsefuns.binary`). -/
inductive InfixKind where
  | juxtapose   -- defaultbinary
  | error       -- errorbinary
  | binary      -- binaryop
  | nbinary     -- nbinaryop: the right operand may be empty
  | arrow       -- arrowop
  | postfix     -- postfixop
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `parseinfo` of `d/parse.d`. `nopr` (-1) is written as 0: the parser never
reads a strength that the handler of the word does not use. -/
structure WordInfo where
  /-- `precedence`, the left binding power -/
  lbp : Nat
  /-- `binaryStrength` -/
  rbp : Nat
  /-- `unaryStrength` -/
  ubp : Nat
  pre : PrefixKind
  inf : InfixKind
  deriving Repr, BEq, Inhabited

/-- The type code of a word (`TCid`, `TCint`, `TCRR`, `TCstring`). Identifiers
and operators are both `word`. -/
inductive TokenKind where
  | word | int | real | string
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The facts about a symbol that never change (`Symbol` in `d/parse.d`). The
mutable ones (protection, lookup flag) live in the dictionary state under `id`. -/
structure SymRef where
  id : Nat
  /-- the name the symbol was created with; a synonym keeps it -/
  name : String
  /-- 0 for global and thread-local symbols -/
  frameID : Nat
  /-- the slot in the frame -/
  index : Nat
  thread : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the binder records on a token (`Token.dictionary` and `Token.entry`;
for the keyword of a scope construct, the dictionary of the new scope, which `d/`
keeps in the tree node). -/
structure Annot where
  sym : Option SymRef := none
  /-- the dictionary in which the lookup started -/
  dict : Nat := 0
  newDict : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- A token. For a string literal `text` is the quoted source form, escapes not
yet processed; `///` strings are rewritten to that form, as `d/lex.d` does. -/
structure Token where
  kind : TokenKind
  text : String
  info : WordInfo
  pos : Pos
  stop : Pos
  /-- whether newlines were skipped just before the token -/
  followsNewline : Bool := false
  /-- filled in by the binder -/
  ann : Option Annot := none
  deriving Repr, BEq, Inhabited

/-- Whether a token is the given operator or keyword word (never a literal). -/
def Token.is (t : Token) (name : String) : Bool := t.kind == .word && t.text == name

def Token.span (t : Token) : Span := ⟨t.pos, t.stop, t.pos⟩

/-- Parse trees (`d/parse.d`). Optional clauses that `d/` marks with `dummyTree`
are `none`; `dummy` is an *empty operand*. -/
inductive ParseTree where
  | token (t : Token)
  | parentheses (left : Token) (contents : ParseTree) (right : Token)
  | emptyParentheses (left right : Token)
  | adjacent (lhs rhs : ParseTree)
  | arrow (lhs : ParseTree) (op : Token) (rhs : ParseTree)
  | quote (op rhs : Token)
  | globalQuote (op rhs : Token)
  | threadQuote (op rhs : Token)
  | localQuote (op rhs : Token)
  | unary (op : Token) (rhs : ParseTree)
  | binary (lhs : ParseTree) (op : Token) (rhs : ParseTree)
  | postfix (lhs : ParseTree) (op : Token)
  | ifThen (ifToken : Token) (predicate thenClause : ParseTree)
  | ifThenElse (ifToken : Token) (predicate thenClause elseClause : ParseTree)
  | try_ (tryToken : Token) (primary : ParseTree)
  | tryThen (tryToken : Token) (primary sequel : ParseTree)
  | tryThenElse (tryToken : Token) (primary sequel alternate : ParseTree)
  | tryElse (tryToken : Token) (primary alternate : ParseTree)
  | tryDo (tryToken : Token) (primary exceptVar doClause : ParseTree)
  | tryThenDo (tryToken : Token) (primary sequel exceptVar doClause : ParseTree)
  | catch_ (catchToken : Token) (primary : ParseTree)
  | whileDo (whileToken : Token) (predicate doClause : ParseTree)
  | whileList (whileToken : Token) (predicate listClause : ParseTree)
  | whileListDo (whileToken : Token) (predicate listClause doClause : ParseTree)
  | for_ (forToken : Token) (loopVar : ParseTree)
      (inClause fromClause toClause whenClause listClause doClause : Option ParseTree)
  | new_ (newToken : Token) (newClass : ParseTree)
      (newParent newInitializer : Option ParseTree)
  | dummy (pos : Pos)
  deriving Inhabited

namespace ParseTree

/-- Combine positions as `combinePositionL` does: the focus is the left one. -/
def _root_.M2Core.Span.left (l r : Span) : Span := ⟨l.start, r.stop, l.focus⟩

/-- `combinePositionM`, for juxtaposition. -/
def _root_.M2Core.Span.middle (l r : Span) : Span := ⟨l.start, r.stop, l.stop⟩

/-- `combinePositionC`, for an infix operator. -/
def _root_.M2Core.Span.center (l : Span) (o : Token) (r : Span) : Span := ⟨l.start, r.stop, o.pos⟩

/-- `combinePositionR`, for a postfix operator. -/
def _root_.M2Core.Span.right (l : Span) (o : Token) : Span := ⟨l.start, o.stop, o.pos⟩

/-- `treePosition` of `d/parser.d`. It walks the whole tree, so a recursion over a
tree should combine the spans of its children instead of calling this. -/
def span : ParseTree → Span
  | .token t => t.span
  | .parentheses l _ r => Span.left l.span r.span
  | .emptyParentheses l r => Span.left l.span r.span
  | .adjacent a b => .middle a.span b.span
  | .arrow a _ b => Span.left a.span b.span
  | .quote o r | .globalQuote o r | .threadQuote o r | .localQuote o r => Span.left o.span r.span
  | .unary o r => Span.left o.span r.span
  | .binary a o b => .center a.span o b.span
  | .postfix a o => .right a.span o
  | .ifThen k _ t => Span.left k.span t.span
  | .ifThenElse k _ _ e => Span.left k.span e.span
  | .try_ k p => Span.left k.span p.span
  | .tryThen k _ s => Span.left k.span s.span
  | .tryThenElse k _ _ a => Span.left k.span a.span
  | .tryElse k _ a => Span.left k.span a.span
  | .tryDo k _ _ d => Span.left k.span d.span
  | .tryThenDo k _ _ _ d => Span.left k.span d.span
  | .catch_ k p => Span.left k.span p.span
  | .whileDo k _ d => Span.left k.span d.span
  | .whileList k _ l => Span.left k.span l.span
  | .whileListDo k _ _ d => Span.left k.span d.span
  | .for_ k v _ _ _ _ l d =>
    match d, l with
    | some d, _ => Span.left k.span d.span
    | none, some l => Span.left k.span l.span
    | none, none => Span.left k.span v.span             -- the parser never builds this
  | .new_ k c p i =>
    match i, p with
    | some i, _ => Span.left k.span i.span
    | none, some p => Span.left k.span p.span
    | none, none => Span.left k.span c.span
  | .dummy p => ⟨p, p, p⟩

/-- The position `d/` reports errors at. -/
def pos (t : ParseTree) : Pos := t.span.focus

end ParseTree

/-- Where a front-end error came from. `fuel` is an internal error: it means the
parser's own recursion bound was too small, never that the input is wrong. -/
inductive ErrorClass where
  | lex | syntax_ | bind | fuel
  deriving Repr, BEq, DecidableEq, Inhabited

def ErrorClass.name : ErrorClass → String
  | .lex => "lex"
  | .syntax_ => "parse"
  | .bind => "bind"
  | .fuel => "fuel"

structure ParseError where
  cls : ErrorClass
  pos : Pos
  /-- the message `d/` prints, without the "error: " prefix -/
  message : String
  deriving Repr, BEq, Inhabited

instance : ToString ParseError := ⟨fun e => s!"{e.pos}: {e.message}"⟩

end M2Core
