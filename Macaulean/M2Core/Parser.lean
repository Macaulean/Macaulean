import M2Core.Lexer

/-!
# The parser (`d/parser.d`)

The Pratt parser of `d/parser.d`, with the same functions and the same handling of
the one-token lookahead and of the `obeylines` flag.

All functions recurse structurally on a fuel argument. The fuel bounds the depth
of the call tree, not the total work. At most a few calls separate two consumed
tokens, so `parserFuel` (a multiple of the token count) cannot run out; if it ever
did, the error has class `fuel`.

`Reader` reads one top-level statement at a time, like `readeval4` of
`d/interp.dd`.
-/

namespace M2Core

/-- The token source: the lookahead slot of `TokenFile` and the rest. -/
structure PState where
  cache : Option Token := none
  tokens : List Token
  /-- the lexical error that ended the token list, if any -/
  lexError : Option ParseError := none
  /-- words that currently have the parse information of a keyword -/
  synonyms : Synonyms := []
  deriving Inhabited

abbrev ParseM := StateT PState (Except ParseError)

private def syntaxError {α} (pos : Pos) (message : String) : ParseM α :=
  throw ⟨.syntax_, pos, message⟩

def Token.isNewline (t : Token) : Bool := t.kind == .word && t.text == newlineName

/-- Whether a token is the given operator or keyword word (never a literal). -/
def Token.is (t : Token) (name : String) : Bool := t.kind == .word && t.text == name

private def resolve : Synonyms → Token → Token
  | [], t => t
  | (name, info) :: rest, t => if t.is name then { t with info } else resolve rest t

private def skipNewlines : List Token → Bool → List Token × Bool
  | t :: rest, saw =>
    if t.isNewline then skipNewlines rest true else (t :: rest, saw)
  | [], saw => ([], saw)

/-- `gettoken(file, obeylines)` -/
def getToken (obeylines : Bool) : ParseM Token := do
  let s ← get
  match s.cache with
  | some t =>
    set { s with cache := none }
    return t
  | none =>
    let (tokens, saw) := if obeylines then (s.tokens, false) else skipNewlines s.tokens false
    match tokens with
    | [] =>
      throw (s.lexError.getD ⟨.fuel, ⟨0, 0⟩, "read past the end of input"⟩)
    | t :: rest =>
      -- the end-of-file token is never used up
      set { s with tokens := if t.is eofName then tokens else rest }
      return resolve s.synonyms { t with followsNewline := saw }

/-- `peektoken(file, obeylines)`. A token peeked in one mode is returned to a
later request in either mode. -/
def peekToken (obeylines : Bool) : ParseM Token := do
  let s ← get
  match s.cache with
  | some t => return t
  | none =>
    let t ← getToken obeylines
    modify fun s => { s with cache := some t }
    return t

private def errorAt {α} (t : Token) : ParseM α := syntaxError t.pos s!"syntax error at '{t.text}'"

/-- Take the next token, which must be the keyword `name`. -/
private def expectWord (name : String) : ParseM Unit := do
  let t ← getToken false
  if !t.is name then syntaxError t.pos s!"syntax error : expected '{name}'"

private def outOfFuel {α} : ParseM α := do
  let t ← peekToken false
  throw ⟨.fuel, t.pos, "parser out of fuel"⟩

mutual

/-- `parse`: an operand is required. Its first token skips newlines. -/
def parseOperand : Nat → Nat → Bool → ParseM ParseTree
  | 0, _, _ => outOfFuel
  | fuel + 1, prec, obeylines => do
    let t ← getToken false
    prefixOp fuel t prec obeylines

/-- `nparse`: the operand may be empty. -/
def parseOptional : Nat → Nat → Bool → ParseM ParseTree
  | 0, _, _ => outOfFuel
  | fuel + 1, prec, obeylines => do
    let t ← peekToken obeylines
    if t.info.lbp > prec then
      let t ← getToken obeylines
      prefixOp fuel t prec obeylines
    else
      return .dummy t.pos

/-- `accumulate`: the infix and postfix loop. -/
def accumulate : Nat → ParseTree → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, e, prec, obeylines => do
    let t ← peekToken obeylines
    if t.info.lbp ≤ prec then return e
    let _ ← getToken obeylines
    let e ← infixOp fuel e t prec obeylines
    accumulate fuel e prec obeylines

/-- The infix handler of `t`, applied to `lhs`. -/
def infixOp : Nat → ParseTree → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _, _ => outOfFuel
  | fuel + 1, lhs, t, _, obeylines => do
    match t.info.inf with
    | .binary => return .binary lhs t (← parseOperand fuel t.info.rbp obeylines)
    | .nbinary => return .binary lhs t (← parseOptional fuel t.info.rbp obeylines)
    | .arrow => return .arrow lhs t (← parseOperand fuel t.info.rbp obeylines)
    -- `postfixop` calls `accumulate`; the caller's loop does the same work
    | .postfix => return .postfix lhs t
    | .juxtapose =>
      if t.followsNewline then
        syntaxError t.pos "missing semicolon or comma on previous line?"
      else
        return .adjacent lhs (← prefixOp fuel t (precSpace - 1) obeylines)
    | .error => errorAt t

/-- The prefix handler of `t`. -/
def prefixOp : Nat → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, t, prec, obeylines => do
    match t.info.pre with
    | .atom => accumulate fuel (.token t) prec obeylines
    | .error => errorAt t
    | .unary =>
      let rhs ← parseOperand fuel (max prec t.info.ubp) obeylines
      accumulate fuel (.unary t rhs) prec obeylines
    | .nunary =>
      let rhs ← parseOptional fuel t.info.ubp obeylines
      accumulate fuel (.unary t rhs) prec obeylines
    | .nnunary =>
      if t.info.lbp ≤ prec then errorAt t
      else
        let rhs ← parseOptional fuel t.info.ubp obeylines
        accumulate fuel (.unary t rhs) prec obeylines
    | .paren close => do
      if (← peekToken false).is close then
        let right ← getToken false
        accumulate fuel (.emptyParentheses t right) prec obeylines
      else
        let contents ← parseOperand fuel t.info.ubp false
        let right ← getToken false
        if right.is close then
          accumulate fuel (.parentheses t contents right) prec obeylines
        else
          syntaxError right.pos s!"expected \"{close}\""
    | .while_ => whileExpr fuel t prec obeylines
    | .for_ => forExpr fuel t prec obeylines
    | .if_ => ifExpr fuel t prec obeylines
    | .try_ => tryExpr fuel t prec obeylines
    | .catch_ =>
      let primary ← parseOperand fuel t.info.ubp obeylines
      accumulate fuel (.catch_ t primary) prec obeylines
    | .new_ => newExpr fuel t prec obeylines
    | .symbol_ => quoteExpr fuel ParseTree.quote t prec obeylines
    | .global_ => quoteExpr fuel ParseTree.globalQuote t prec obeylines
    | .threadLocal_ => quoteExpr fuel ParseTree.threadQuote t prec obeylines
    | .local_ => quoteExpr fuel ParseTree.localQuote t prec obeylines

/-- `unarysymbol` and friends: the next token must be a word. -/
def quoteExpr : Nat → (Token → Token → ParseTree) → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _, _ => outOfFuel
  | fuel + 1, mk, op, prec, obeylines => do
    let arg ← getToken false
    if arg.kind != .word then syntaxError arg.pos s!"syntax error: {arg.text}"
    else accumulate fuel (mk op arg) prec obeylines

def ifExpr : Nat → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, kw, prec, obeylines => do
    let predicate ← parseOperand fuel kw.info.ubp false
    expectWord "then"
    let thenClause ← parseOperand fuel (wordInfo "then").ubp obeylines
    if (← peekToken obeylines).is "else" then
      let _ ← getToken obeylines
      let elseClause ← parseOperand fuel (wordInfo "else").ubp obeylines
      accumulate fuel (.ifThenElse kw predicate thenClause elseClause) prec obeylines
    else
      accumulate fuel (.ifThen kw predicate thenClause) prec obeylines

def whileExpr : Nat → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, kw, prec, obeylines => do
    let predicate ← parseOperand fuel kw.info.ubp false
    let t ← getToken false
    if t.is "do" then
      let doClause ← parseOperand fuel (wordInfo "do").ubp obeylines
      accumulate fuel (.whileDo kw predicate doClause) prec obeylines
    else if t.is "list" then
      let listClause ← parseOperand fuel (wordInfo "list").ubp obeylines
      if (← peekToken obeylines).is "do" then
        let _ ← getToken obeylines
        let doClause ← parseOperand fuel (wordInfo "do").ubp obeylines
        accumulate fuel (.whileListDo kw predicate listClause doClause) prec obeylines
      else
        accumulate fuel (.whileList kw predicate listClause) prec obeylines
    else
      syntaxError t.pos "syntax error : expected 'do' or 'list'"

/-- `unaryfor` -/
def forExpr : Nat → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, kw, prec, obeylines => do
    let variable_ ← parseOperand fuel kw.info.ubp false
    let t ← getToken false
    -- an `in` clause, or optional `from` and `to` clauses
    let mut t := t
    let mut inClause : Option ParseTree := none
    let mut fromClause : Option ParseTree := none
    let mut toClause : Option ParseTree := none
    let mut whenClause : Option ParseTree := none
    if t.is "in" then
      inClause := some (← parseOperand fuel (wordInfo "in").ubp false)
      t ← getToken false
    else
      if t.is "from" then
        fromClause := some (← parseOperand fuel (wordInfo "from").ubp false)
        t ← getToken false
      if t.is "to" then
        toClause := some (← parseOperand fuel (wordInfo "to").ubp false)
        t ← getToken false
    if t.is "when" then
      whenClause := some (← parseOperand fuel (wordInfo "when").ubp false)
      t ← getToken false
    if t.is "do" then
      let doClause ← parseOperand fuel (wordInfo "do").ubp obeylines
      accumulate fuel
        (.for_ kw variable_ inClause fromClause toClause whenClause none (some doClause))
        prec obeylines
    else if t.is "list" then
      let listClause ← parseOperand fuel (wordInfo "list").ubp obeylines
      let mut doClause : Option ParseTree := none
      if (← peekToken obeylines).is "do" then
        let _ ← getToken obeylines
        doClause := some (← parseOperand fuel (wordInfo "do").ubp obeylines)
      accumulate fuel
        (.for_ kw variable_ inClause fromClause toClause whenClause (some listClause) doClause)
        prec obeylines
    else
      syntaxError t.pos "syntax error : expected 'do' or 'list'"

/-- `unarytry` -/
def tryExpr : Nat → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, kw, prec, obeylines => do
    let primary ← parseOperand fuel kw.info.ubp obeylines
    if (← peekToken obeylines).is "else" then
      let _ ← getToken false
      let alternate ← parseOperand fuel (wordInfo "else").ubp obeylines
      accumulate fuel (.tryElse kw primary alternate) prec obeylines
    else if (← peekToken obeylines).is "then" then
      let _ ← getToken false
      let sequel ← parseOperand fuel (wordInfo "then").ubp obeylines
      if (← peekToken obeylines).is "except" then
        let exceptToken ← getToken false
        let variable_ ← parseOperand fuel (wordInfo "except").ubp obeylines
        if (← peekToken obeylines).is "do" then
          let _ ← getToken false
          let doClause ← parseOperand fuel (wordInfo "do").ubp obeylines
          accumulate fuel (.tryThenDo kw primary sequel variable_ doClause) prec obeylines
        else syntaxError exceptToken.pos "syntax error: expected 'do'"
      else if (← peekToken obeylines).is "else" then
        let _ ← getToken false
        let alternate ← parseOperand fuel (wordInfo "else").ubp obeylines
        accumulate fuel (.tryThenElse kw primary sequel alternate) prec obeylines
      else
        accumulate fuel (.tryThen kw primary sequel) prec obeylines
    else if (← peekToken obeylines).is "except" then
      let exceptToken ← getToken false
      let variable_ ← parseOperand fuel (wordInfo "except").ubp obeylines
      if (← peekToken obeylines).is "do" then
        let _ ← getToken false
        let doClause ← parseOperand fuel (wordInfo "do").ubp obeylines
        accumulate fuel (.tryDo kw primary variable_ doClause) prec obeylines
      else syntaxError exceptToken.pos "syntax error: expected 'do'"
    else
      accumulate fuel (.try_ kw primary) prec obeylines

/-- `unarynew` -/
def newExpr : Nat → Token → Nat → Bool → ParseM ParseTree
  | 0, _, _, _ => outOfFuel
  | fuel + 1, kw, prec, obeylines => do
    let newClass ← parseOperand fuel kw.info.ubp obeylines
    let mut parent : Option ParseTree := none
    let mut init : Option ParseTree := none
    if (← peekToken obeylines).is "of" then
      let _ ← getToken obeylines
      parent := some (← parseOperand fuel (wordInfo "of").ubp obeylines)
    if (← peekToken obeylines).is "from" then
      let _ ← getToken obeylines
      init := some (← parseOperand fuel (wordInfo "from").ubp obeylines)
    accumulate fuel (.new_ kw newClass parent init) prec obeylines

end

/-! ## Reading statements -/

/-- Fuel for any sequence of statements over these tokens. -/
def parserFuel (tokens : List Token) : Nat := 6 * tokens.length + 32

/-- A source unit being read one statement at a time. -/
structure Reader where
  state : PState
  fuel : Nat
  deriving Inhabited

namespace Reader

def ofLexed (lexed : Lexed) : Reader :=
  { state := { tokens := lexed.tokens, lexError := lexed.error }
    fuel := parserFuel lexed.tokens }

def ofBytes (source : List UInt8) : Reader := ofLexed (lexBytes source)

def ofString (source : String) : Reader := ofLexed (lex source)

/-- Read with these synonyms from here on. The evaluator calls this after a
statement that exports new ones. -/
def withSynonyms (r : Reader) (synonyms : Synonyms) : Reader :=
  { r with state := { r.state with synonyms } }

/-- A top-level statement: its tree and whether `;` ended it (so that its value
is not printed). -/
structure Statement where
  tree : ParseTree
  semicolon : Bool
  deriving Inhabited

inductive Step where
  | eof
  | statement (s : Statement) (rest : Reader)
  | error (e : ParseError)
  deriving Inhabited

/-- Skip the newlines before a statement. -/
private def skipBlank : Nat → ParseM Bool
  | 0 => outOfFuel
  | fuel + 1 => do
    let t ← peekToken true
    if t.is eofName then return false
    else if t.isNewline || t.is eocName then
      let _ ← getToken true
      skipBlank fuel
    else return true

private def readStatement (fuel : Nat) : ParseM (Option Statement) := do
  if !(← skipBlank fuel) then return none
  let tree ← parseOperand fuel precStatement true
  let t ← getToken true
  if t.is ";" then return some ⟨tree, true⟩
  else if t.isNewline || t.is eocName || t.is eofName then return some ⟨tree, false⟩
  else syntaxError t.pos s!"syntax error: unmatched {t.text}"

/-- One iteration of the loop of `readeval4`, without binding or evaluation. -/
def next (r : Reader) : Step :=
  match (readStatement r.fuel).run r.state with
  | .error e => .error e
  | .ok (none, _) => .eof
  | .ok (some s, state) => .statement s { r with state }

end Reader

/-- Whether a statement is the bare `end`, which makes `readeval4` stop reading
the file (its value is the symbol `end`). -/
def Reader.Statement.isEnd (s : Reader.Statement) : Bool :=
  match s.tree with
  | .token t => t.is "end"
  | _ => false

/-- What reading a whole source unit produced. -/
structure UnitResult where
  statements : List Reader.Statement
  error : Option ParseError := none
  /-- reading stopped at a top-level `end` -/
  stoppedAtEnd : Bool := false
  /-- where the statement containing the error begins -/
  errorStatement : Option Pos := none
  deriving Inhabited

/-- Where the next statement begins. -/
def Reader.nextStart (r : Reader) : Option Pos :=
  (r.state.cache.toList ++ r.state.tokens).find? (fun t => !t.isNewline) |>.map (·.pos)

private def readAll (stopAtEnd : Bool) : Nat → Reader → List Reader.Statement → UnitResult
  | 0, _, acc => { statements := acc.reverse, error := some ⟨.fuel, ⟨0, 0⟩, "reader out of fuel"⟩ }
  | fuel + 1, r, acc =>
    match r.next with
    | .eof => { statements := acc.reverse }
    | .error e => { statements := acc.reverse, error := some e, errorStatement := r.nextStart }
    | .statement s rest =>
      if stopAtEnd && s.isEnd then { statements := (s :: acc).reverse, stoppedAtEnd := true }
      else readAll stopAtEnd fuel rest (s :: acc)

/-- Parse a source unit, stopping at the first error or at a top-level `end`.
With `stopAtEnd := false` the text after `end`, which M2 never reads, is parsed
too. -/
def parseUnit (r : Reader) (stopAtEnd : Bool := true) : UnitResult :=
  -- every statement uses at least one token
  readAll stopAtEnd (r.state.tokens.length + 1) r []

def parseSource (source : String) (synonyms : Synonyms := []) : UnitResult :=
  parseUnit ((Reader.ofString source).withSynonyms synonyms)

end M2Core
