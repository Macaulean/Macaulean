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
  deriving Repr, BEq, Inhabited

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
private def spanL (l r : Span) : Span := ⟨l.start, r.stop, l.focus⟩

/-- `treePosition` of `d/parser.d`. -/
def span : ParseTree → Span
  | .token t => t.span
  | .parentheses l _ r => spanL l.span r.span
  | .emptyParentheses l r => spanL l.span r.span
  | .adjacent a b =>
    let l := a.span; let r := b.span
    ⟨l.start, r.stop, l.stop⟩                       -- combinePositionM
  | .arrow a _ b => spanL a.span b.span
  | .quote o r | .globalQuote o r | .threadQuote o r | .localQuote o r => spanL o.span r.span
  | .unary o r => spanL o.span r.span
  | .binary a o b => ⟨a.span.start, b.span.stop, o.pos⟩   -- combinePositionC
  | .postfix a o => ⟨a.span.start, o.stop, o.pos⟩          -- combinePositionR
  | .ifThen k _ t => spanL k.span t.span
  | .ifThenElse k _ _ e => spanL k.span e.span
  | .try_ k p => spanL k.span p.span
  | .tryThen k _ s => spanL k.span s.span
  | .tryThenElse k _ _ a => spanL k.span a.span
  | .tryElse k _ a => spanL k.span a.span
  | .tryDo k _ _ d => spanL k.span d.span
  | .tryThenDo k _ _ _ d => spanL k.span d.span
  | .catch_ k p => spanL k.span p.span
  | .whileDo k _ d => spanL k.span d.span
  | .whileList k _ l => spanL k.span l.span
  | .whileListDo k _ _ d => spanL k.span d.span
  | .for_ k v _ _ _ _ l d =>
    match d, l with
    | some d, _ => spanL k.span d.span
    | none, some l => spanL k.span l.span
    | none, none => spanL k.span v.span             -- the parser never builds this
  | .new_ k c p i =>
    match i, p with
    | some i, _ => spanL k.span i.span
    | none, some p => spanL k.span p.span
    | none, none => spanL k.span c.span
  | .dummy p => ⟨p, p, p⟩

/-- The position `d/` reports errors at. -/
def pos (t : ParseTree) : Pos := t.span.focus

end ParseTree

/-- Where a front-end error came from. `fuel` is an internal error: it means the
parser's own recursion bound was too small, never that the input is wrong. -/
inductive ErrorClass where
  | lex | syntax_ | fuel
  deriving Repr, BEq, DecidableEq, Inhabited

def ErrorClass.name : ErrorClass → String
  | .lex => "lex"
  | .syntax_ => "parse"
  | .fuel => "fuel"

structure ParseError where
  cls : ErrorClass
  pos : Pos
  /-- the message `d/` prints, without the "error: " prefix -/
  message : String
  deriving Repr, BEq, Inhabited

instance : ToString ParseError := ⟨fun e => s!"{e.pos}: {e.message}"⟩

end M2Core
