import M2Core.Syntax

/-!
# The operator and keyword table

A transcription of the table-building code in `d/binding.d`. `declarations` lists
the same calls, with the same helper names, in the same order, and `build` assigns
precedences the way `bumpPrecedence` does. To audit it, read the two side by side.
-/

namespace M2Core

/-- The strength passed as `rprec` to `special` in `d/binding.d`. -/
inductive Strength where
  | wide | narrow | current
  deriving Repr

/-- One statement of the table-building code in `d/binding.d`. -/
inductive Decl where
  | bumpPrecedence
  | markWide                       -- `wide := prec`
  | markNarrow                     -- `narrow := prec`
  | unaryword (s : String)
  | postfix_ (s : String)
  | unarybinaryleft (s : String)
  | unarybinaryright (s : String)
  | binaryleft (s : String)
  | nright (s : String)
  | nleftword (s : String)
  | nunarybinaryleft (s : String)
  | token (s : String)
  | binaryright (s : String)
  | binaryrightArrow (s : String)  -- `binaryright(s, arrowop)`
  | binaryrightword (s : String)
  | parens (left right : String)
  | special (s : String) (handler : PrefixKind) (rprec : Strength)

/-- The word names the D code gives to the artificial tokens. -/
def eofName : String := "-*end of file*-"
def eocName : String := "-*end of cell*-"
def newlineName : String := "-*newline*-"

open Decl PrefixKind in
def declarations : List Decl := [
  .bumpPrecedence,
    .nleftword eofName,
  .bumpPrecedence,
    .nleftword eocName,
  .bumpPrecedence,                                  -- precRightParen
  .bumpPrecedence,
    .nright ";",
    .nleftword newlineName,
  .bumpPrecedence,
    .nunarybinaryleft ",",
  .bumpPrecedence,
    .markWide,
    .token "else", .token "then", .token "do", .token "list", .token "except",
  .bumpPrecedence,
    .binaryright ":=", .binaryright "=", .binaryright "<-", .binaryrightArrow "->",
    .binaryright "=>", .binaryright ">>",
  .bumpPrecedence,
    .token "when", .token "of", .token "in", .token "from", .token "to",
    .markNarrow,
  .bumpPrecedence,
    .unarybinaryleft "<<",
  .bumpPrecedence,
    .unarybinaryright "|-",
  .bumpPrecedence,
    .binaryright "===>", .unarybinaryright "<===",
  .bumpPrecedence,
    .binaryright "<==>",
  .bumpPrecedence,
    .binaryright "==>", .unarybinaryright "<==",
  .bumpPrecedence,
    .binaryrightword "or", .unarybinaryright "??",
  .bumpPrecedence,
    .binaryrightword "xor",
  .bumpPrecedence,
    .binaryrightword "and",
  .bumpPrecedence,
    .unaryword "not",
  .bumpPrecedence,
    .unarybinaryright "<", .unarybinaryright ">", .unarybinaryright "<=",
    .unarybinaryright ">=", .binaryright "===", .binaryright "==",
    .unarybinaryright "?", .binaryright "=!=", .binaryright "!=",
    .unarybinaryright "~",
  .bumpPrecedence,
    .binaryleft "||",
  .bumpPrecedence,
    .binaryright ":",
  .bumpPrecedence,
    .binaryleft "|",
  .bumpPrecedence,
    .binaryleft "^^",
  .bumpPrecedence,
    .binaryleft "&",
  .bumpPrecedence,
    .binaryleft "..", .binaryleft "..<",
  .bumpPrecedence,
    .unarybinaryleft "-", .unarybinaryleft "+", .binaryleft "++",
  .bumpPrecedence,
    .binaryleft "·",
  .bumpPrecedence,
    .binaryleft "**", .binaryleft "⊠", .binaryleft "⧢",
  .bumpPrecedence,                                  -- precBracket
    .parens "[" "]", .parens "<|" "|>",
  .bumpPrecedence,
    .binaryright "\\\\", .unarybinaryleft "*", .binaryleft "/", .binaryright "\\",
    .binaryleft "%", .binaryleft "//",
  .bumpPrecedence,
    .binaryright "@",
  .bumpPrecedence,                                  -- precSpace
    .binaryright "SPACE",
    .parens "(" ")", .parens "{" "}",
    .special "TEST" unary .wide,
    .special "time" unary .wide,
    .special "timing" unary .wide,
    .special "elapsedTime" unary .wide,
    .special "elapsedTiming" unary .wide,
    .special "breakpoint" unary .wide,
    .special "profile" unary .wide,
    .special "shield" unary .wide,
    .special "trap" unary .wide,
    .special "throw" nunary .wide,
    .special "return" nunary .wide,
    .special "break" nunary .wide,
    .special "continue" nunary .wide,
    .special "step" nunary .wide,
    .special "finish" nunary .wide,
    .special "new" new_ .narrow,
    .special "for" for_ .narrow,
    .special "while" while_ .wide,
    .special "if" if_ .wide,
    .special "try" try_ .wide,
    .special "catch" catch_ .wide,
  .bumpPrecedence,
    .postfix_ "(*)",
  .bumpPrecedence,
    .binaryleft "@@", .binaryleft "@@?",
  .bumpPrecedence,
    .postfix_ "^~", .postfix_ "_~", .postfix_ "_*", .postfix_ "^*",
  .bumpPrecedence,
    .binaryleft "^", .binaryleft "^>", .binaryleft "^>=", .binaryleft "^<",
    .binaryleft "^<=", .binaryleft "^**", .binaryleft "|_", .binaryleft "_",
    .binaryleft "_>", .binaryleft "_>=", .binaryleft "_<", .binaryleft "_<=",
    .unarybinaryleft "#", .binaryleft "#?", .binaryleft ".", .binaryleft ".?",
  .bumpPrecedence,
    .postfix_ "!", .postfix_ "^!", .postfix_ "_!",
  .bumpPrecedence,
    .special "symbol" symbol_ .current,
    .special "global" global_ .current,
    .special "threadLocal" threadLocal_ .current,
    .special "local" local_ .current
]

/-- `precSpace` of `d/binding.d`: the strength of ordinary words. -/
def precSpace : Nat := 62

/-- `precRightParen`. -/
def precRightParen : Nat := 6

/-- The strength of a top-level statement: `SemicolonW.parse.precedence`. -/
def precStatement : Nat := 8

/-- The parse information of identifiers and literals (`parseWORD`). -/
def wordDefault : WordInfo := ⟨precSpace, 0, 0, .atom, .juxtapose⟩

/-- One table entry. `punct` records whether the D code `install`s the word in the
lexer's tree of operator strings. -/
structure Entry where
  name : String
  info : WordInfo
  punct : Bool
  deriving Repr, Inhabited

private structure BuildState where
  prec : Nat := 0
  wide : Nat := 0
  narrow : Nat := 0
  entries : List Entry := []          -- most recent first

private def BuildState.add (s : BuildState) (name : String) (punct : Bool)
    (info : WordInfo) : BuildState :=
  { s with entries := ⟨name, info, punct⟩ :: s.entries }

private def buildStep (s : BuildState) : Decl → BuildState :=
  let p := s.prec
  fun
  | .bumpPrecedence => { s with prec := p + 2 }
  | .markWide => { s with wide := p }
  | .markNarrow => { s with narrow := p }
  | .unaryword w => s.add w false ⟨p, 0, p, .unary, .juxtapose⟩
  | .postfix_ w => s.add w true ⟨p, 0, 0, .error, .postfix⟩
  | .unarybinaryleft w =>
    -- `SharpS.symbol.word.parse.unaryStrength = precSpace-1`
    let u := if w == "#" then precSpace - 1 else p
    s.add w true ⟨p, p, u, .unary, .binary⟩
  | .unarybinaryright w => s.add w true ⟨p, p - 1, p, .unary, .binary⟩
  | .binaryleft w => s.add w true ⟨p, p, 0, .error, .binary⟩
  | .nright w => s.add w true ⟨p, p - 1, 0, .error, .nbinary⟩
  | .nleftword w => s.add w false ⟨p, p, 0, .error, .nbinary⟩
  | .nunarybinaryleft w => s.add w true ⟨p, p, p, .nnunary, .nbinary⟩
  | .token w => s.add w false ⟨p, 0, p, .error, .error⟩
  | .binaryright w => s.add w true ⟨p, p - 1, 0, .error, .binary⟩
  | .binaryrightArrow w => s.add w true ⟨p, p - 1, 0, .error, .arrow⟩
  | .binaryrightword w => s.add w false ⟨p, p - 1, 0, .error, .binary⟩
  | .parens l r =>
    (s.add l true ⟨p, 0, precRightParen, .paren r, .juxtapose⟩).add r true
      ⟨precRightParen, 0, 0, .error, .error⟩
  | .special w h strength =>
    let u := match strength with
      | .wide => s.wide
      | .narrow => s.narrow
      | .current => p
    s.add w false ⟨precSpace, 0, u, h, .juxtapose⟩

/-- `opsWithBinaryMethod` of `d/binding.d`. -/
def opsWithBinaryMethod : List String := [
  "<<", ">>", "==", "?", "||", "<==>", "|-", "??", "==>", "===>", "<==", "<===",
  ":", "|", "^^", "&", "..", "..<", "-", "+", "++", "**", "*", "\\\\", "/", "\\",
  "%", "//", "@", "SPACE", "@@", "@@?", "or", "and", "xor", "~", "|_",
  "^", "_", "^>", "_>", "^>=", "_>=", "^<", "_<", "^<=", "_<=", "^**", "·", "⊠", "⧢"]

/-- `opsWithUnaryMethod`. -/
def opsWithUnaryMethod : List String := [
  "*", "-", "+", "<<", "??", "<==", "<===", "~", "not", "|-", "?", "<", ">", "<=", ">="]

/-- `opsWithPostfixMethod`. -/
def opsWithPostfixMethod : List String := [
  "!", "^!", "_!", "(*)", "^*", "_*", "^~", "_~"]

/-- The binary operators for which `d/binding.d` makes no `op=` word. -/
def noAugmentedAssignment : List String := [
  "_<", "_<=", "_>", "_>=", "^<", "^<=", "^>", "^>=",
  "==", "<==", "<===", ":", "SPACE", "or", "and", "xor", "?"]

/-- The augmented assignment operators; they get the precedence of `=`. -/
def augmentedAssignmentOperators : List String :=
  (opsWithBinaryMethod.filter (fun op => !noAugmentedAssignment.contains op)).map (· ++ "=")

private def augmentedEntries : List Entry :=
  augmentedAssignmentOperators.map fun w => ⟨w, ⟨14, 13, 0, .error, .binary⟩, true⟩

/-- Every word with non-default parse information, in declaration order. -/
def wordTable : List Entry :=
  (declarations.foldl buildStep {}).entries.reverse ++ augmentedEntries

/-- The identifier-shaped words of the table (keywords). -/
def keywordTable : List Entry :=
  wordTable.filter fun e => !e.punct || e.name == "SPACE"

/-- The operator strings the lexer recognizes by longest match, as bytes. -/
def punctTable : List (List UInt8 × Entry) :=
  (wordTable.filter fun e => e.punct && e.name != "SPACE").map
    fun e => (e.name.toUTF8.data.toList, e)

private def findInfo (name : String) : List Entry → WordInfo
  | [] => wordDefault
  | e :: es => if e.name == name then e.info else findInfo name es

/-- The parse information of an identifier-shaped word (`makeUniqueWord`). -/
def identifierInfo (name : String) : WordInfo := findInfo name keywordTable

/-- The parse information of a mathematical-operator word. -/
def mathWordInfo (name : String) : WordInfo := findInfo name wordTable

/-- The parse information of any word of the table. -/
def wordInfo (name : String) : WordInfo := findInfo name wordTable

/-! ## Synonyms

`export {"→" => "->"}` creates the word `→` with the parse information of `->`
(`storeInDictionary`, `d/evaluate.d`), so the grammar can grow while Core loads.
The table of such words is therefore an input of the parser, not of the lexer.
-/

/-- Words whose parse information differs from what the lexer assigns. -/
abbrev Synonyms := List (String × WordInfo)

/-- The synonyms of keywords that `m2/exports.m2` exports. They are in force for
every file read after Core has loaded (packages, tests, user input), but not for
the files of Core itself that precede `exports.m2`. -/
def coreSynonyms : Synonyms :=
  [("threadVariable", "threadLocal"), ("⊗", "**"), ("←", "<-"), ("→", "->"), ("⇒", "=>"),
   ("≠", "!="), ("⊕", "++"), ("≪", "<<"), ("≫", ">>"), ("∧", "and"), ("∨", "or"),
   ("≤", "<="), ("≥", ">="), ("⊢", "|-")].map fun (alias_, target) => (alias_, wordInfo target)

end M2Core
