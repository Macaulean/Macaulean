import M2Core.Words

/-!
# The lexer (`d/lex.d`, `d/ctype.d`)

The lexer works on **bytes**. It turns a whole source unit into a list of tokens
in which every newline is a token; the parser skips them when it asks for a token
with `obeylines = false`, which is what `gettoken` does. A lexical error ends the
list and is only reported if the parser reaches it, so text after a statement that
stops the file (`end`) can contain anything.
-/

namespace M2Core

/-! ## Character classes (`d/ctype.d`) -/

namespace Char8

def isDigit (c : UInt8) : Bool := '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8
def isAlpha (c : UInt8) : Bool :=
  ('a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8) || 128 ≤ c
def isAlnum (c : UInt8) : Bool :=
  isAlpha c || isDigit c || c == '$'.toUInt8 || c == '\''.toUInt8
def isWhite (c : UInt8) : Bool := c == ' '.toUInt8 || c == '\t'.toUInt8 || c == '\r'.toUInt8
def isBinDigit (c : UInt8) : Bool := c == '0'.toUInt8 || c == '1'.toUInt8
def isOctDigit (c : UInt8) : Bool := '0'.toUInt8 ≤ c && c ≤ '7'.toUInt8
def isHexDigit (c : UInt8) : Bool :=
  isDigit c || ('a'.toUInt8 ≤ c && c ≤ 'f'.toUInt8) || ('A'.toUInt8 ≤ c && c ≤ 'F'.toUInt8)

/-- Whether two bytes start a mathematical-operator character. -/
def isMathOperator (c1 c2 : UInt8) : Bool :=
  let c : Nat := c1.toNat * 256 + c2.toNat
  (c &&& 0xffe0) == 0xc2a0 || c == 0xc397 || c == 0xc3b7 ||
  (c &&& 0xfffe) == 0xe286 || (c &&& 0xfff8) == 0xe288 || c == 0xe29f ||
  (c &&& 0xfffc) == 0xe2a4 || (c &&& 0xfff8) == 0xe2a8

/-- `ismathoperator(peek2(file))` -/
def startsMathOperator : List UInt8 → Bool
  | c1 :: c2 :: _ => isMathOperator c1 c2
  | _ => false

/-- `utf8charlength` -/
def utf8Length (c : UInt8) : Nat :=
  if c &&& 0x80 == 0 then 1
  else if c &&& 0xe0 == 0xc0 then 2
  else if c &&& 0xf0 == 0xe0 then 3
  else 4

end Char8

/-! ## Bytes to text -/

/-- The character standing for a byte that is not part of valid UTF-8. -/
private def strayByte (b : UInt8) : Char := Char.ofNat (0xF700 + b.toNat)

private def isCont (b : UInt8) : Bool := 0x80 ≤ b && b < 0xC0

/-- The character starting with byte `b`, and how many bytes of `rest` it uses.
The characters standing for stray bytes are not decoded: their encodings are
kept as three stray bytes, so that `bytesOfText` is an inverse. -/
private def decodeOne (b : UInt8) (rest : List UInt8) : Char × Nat :=
  let stray := (strayByte b, 0)
  if b < 0x80 then (Char.ofNat b.toNat, 0)
  else if 0xC2 ≤ b && b < 0xE0 then
    match rest with
    | b1 :: _ =>
      if isCont b1 then (Char.ofNat ((b.toNat - 0xC0) * 64 + (b1.toNat - 0x80)), 1) else stray
    | [] => stray
  else if 0xE0 ≤ b && b < 0xF0 then
    match rest with
    | b1 :: b2 :: _ =>
      let n := (b.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)
      if isCont b1 && isCont b2 && 0x800 ≤ n && (n < 0xD800 || 0xE000 ≤ n)
          && !(0xF700 ≤ n && n < 0xF800) then (Char.ofNat n, 2)
      else stray
    | _ => stray
  else if 0xF0 ≤ b && b < 0xF5 then
    match rest with
    | b1 :: b2 :: b3 :: _ =>
      let n := (b.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096
        + (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)
      if isCont b1 && isCont b2 && isCont b3 && 0x10000 ≤ n && n < 0x110000 then (Char.ofNat n, 3)
      else stray
    | _ => stray
  else stray

/-- `skip` counts the continuation bytes of the previous character. -/
private def decodeUTF8 : List UInt8 → Nat → List Char → List Char
  | [], _, acc => acc.reverse
  | _ :: rest, skip + 1, acc => decodeUTF8 rest skip acc
  | b :: rest, 0, acc =>
    let (c, n) := decodeOne b rest
    decodeUTF8 rest n (c :: acc)

/-- Token text from bytes. A byte outside valid UTF-8 becomes the private-use
character `U+F700 + byte`, so nothing is lost. -/
def textOfBytes (bs : List UInt8) : String := String.ofList (decodeUTF8 bs 0 [])

/-- The UTF-8 encoding of a code point below `0x200000` (`utf8` in
`d/parser.d`). -/
def utf8Bytes (n : Nat) : List UInt8 :=
  let cont (k : Nat) : UInt8 := UInt8.ofNat (0x80 + k % 64)
  if n < 0x80 then [UInt8.ofNat n]
  else if n < 0x800 then [UInt8.ofNat (0xC0 + n / 64), cont n]
  else if n < 0x10000 then [UInt8.ofNat (0xE0 + n / 4096), cont (n / 64), cont n]
  else if n < 0x200000 then
    [UInt8.ofNat (0xF0 + n / 262144), cont (n / 4096), cont (n / 64), cont n]
  else []

/-- The source bytes of a token text: the inverse of `textOfBytes`. -/
def bytesOfText (s : String) : List UInt8 :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if 0xF700 ≤ n && n < 0xF800 then [UInt8.ofNat (n - 0xF700)] else utf8Bytes n

/-! ## The input cursor (`PosFile`, `d/stdiop.d`) -/

structure Cursor where
  input : List UInt8
  line : Nat := 1
  col : Nat := 0
  deriving Inhabited

namespace Cursor

def pos (c : Cursor) : Pos := ⟨c.line, c.col⟩

def peek (c : Cursor) : Option UInt8 := c.input.head?

def peekAt (c : Cursor) (i : Nat) : Option UInt8 := c.input[i]?

/-- Whether the byte at offset `i` exists and satisfies `p`. -/
def test (c : Cursor) (i : Nat) (p : UInt8 → Bool) : Bool :=
  match c.peekAt i with
  | some b => p b
  | none => false

def isAt (c : Cursor) (i : Nat) (ch : Char) : Bool := c.test i (· == ch.toUInt8)

private def after (b : UInt8) (rest : List UInt8) (line col : Nat) : Cursor :=
  if b == '\n'.toUInt8 then ⟨rest, line + 1, 0⟩
  else if b == '\t'.toUInt8 then ⟨rest, line, (col + 8) / 8 * 8⟩
  else ⟨rest, line, col + 1⟩

/-- `getc`: consume one byte. -/
def skip (c : Cursor) : Cursor :=
  match c.input with
  | [] => c
  | b :: rest => after b rest c.line c.col

/-- Consume one byte into a reversed accumulator. -/
def take (c : Cursor) (acc : List UInt8) : Cursor × List UInt8 :=
  match c.input with
  | [] => (c, acc)
  | b :: rest => (after b rest c.line c.col, b :: acc)

def takeN : Nat → Cursor → List UInt8 → Cursor × List UInt8
  | 0, c, acc => (c, acc)
  | n + 1, c, acc =>
    let (c', acc') := c.take acc
    takeN n c' acc'

private def takeWhileAux (p : UInt8 → List UInt8 → Bool) :
    List UInt8 → Nat → Nat → List UInt8 → Cursor × List UInt8
  | [], line, col, acc => (⟨[], line, col⟩, acc)
  | b :: rest, line, col, acc =>
    if p b rest then
      let c := after b rest line col
      takeWhileAux p rest c.line c.col (b :: acc)
    else (⟨b :: rest, line, col⟩, acc)

/-- Consume bytes while `p byte rest` holds. -/
def takeWhile (c : Cursor) (p : UInt8 → List UInt8 → Bool) (acc : List UInt8) :
    Cursor × List UInt8 :=
  takeWhileAux p c.input c.line c.col acc

end Cursor

/-! ## White space and comments (`skipwhite`) -/

/-- The inside of a `-* … *-` comment, copying the `until` loop of `skipwhite`.
When a `*` is not followed by `-`, the loop also swallows the next byte, so `**-`
does **not** close a comment. `none` means the input ended first. -/
private def skipBlockComment : List UInt8 → Nat → Nat → Option Cursor
  | [], _, _ => none
  | b :: rest, line, col =>
    let c := Cursor.skip ⟨b :: rest, line, col⟩
    if b == '*'.toUInt8 then
      match rest with
      | [] => none
      | d :: rest' =>
        if d == '-'.toUInt8 then some (Cursor.skip c)
        else
          let c' := Cursor.skip c
          skipBlockComment rest' c'.line c'.col
    else skipBlockComment rest c.line c.col

/-! ## Literals -/

private def lexError (pos : Pos) (message : String) : ParseError := ⟨.lex, pos, message⟩

/-- `getstringslashes`: the bytes of a `///` string, rewritten as a quoted
string. `acc` is reversed; the cursor is just past the opening `///`. -/
private def slashStringBody (start : Pos) :
    Nat → Cursor → List UInt8 → Except ParseError (Cursor × List UInt8)
  | 0, _, _ => .error ⟨.fuel, start, "lexer out of fuel"⟩
  | fuel + 1, c, acc =>
    match c.peek with
    | none => .error (lexError start "EOF in string /// ... /// beginning here")
    | some ch =>
      let c := c.skip
      if ch == '/'.toUInt8 && c.isAt 0 '/' && c.isAt 1 '/' then
        if c.isAt 2 '/' then
          -- one literal slash of a longer run; `ch` stays '/', so look again
          slashRun fuel c.skip.skip ('/'.toUInt8 :: acc)
        else .ok (c.skip.skip, '"'.toUInt8 :: acc)
      else
        let acc := if ch == '"'.toUInt8 || ch == '\\'.toUInt8 then '\\'.toUInt8 :: acc else acc
        slashStringBody start fuel c (ch :: acc)
where
  /-- The inner `while` of `getstringslashes`, entered with `ch = '/'`. -/
  slashRun : Nat → Cursor → List UInt8 → Except ParseError (Cursor × List UInt8)
  | 0, _, _ => .error ⟨.fuel, start, "lexer out of fuel"⟩
  | fuel + 1, c, acc =>
    if c.isAt 0 '/' && c.isAt 1 '/' && c.isAt 2 '/' then
      slashRun fuel c.skip.skip ('/'.toUInt8 :: acc)
    else if c.isAt 0 '/' && c.isAt 1 '/' then .ok (c.skip.skip, '"'.toUInt8 :: acc)
    else slashStringBody start fuel c ('/'.toUInt8 :: acc)

private def isSimpleEscape (c : UInt8) : Bool :=
  "\"rabntvfeE\\".toUTF8.data.toList.contains c || Char8.isOctDigit c

/-- `getstring`, after the opening quote. `hex` counts the hex digits still
required by `\x` or `\u`. -/
private def stringBody (start : Pos) :
    List UInt8 → Nat → Nat → Bool → Nat → List UInt8 → Except ParseError (Cursor × List UInt8)
  | [], _, _, _, _, _ => .error (lexError start "EOF in string beginning here")
  | ch :: rest, line, col, escaped, hex, acc =>
    let c := Cursor.skip ⟨ch :: rest, line, col⟩
    let acc := ch :: acc
    if hex > 0 then
      if Char8.isHexDigit ch then stringBody start rest c.line c.col escaped (hex - 1) acc
      else .error (lexError start s!"expected {hex} more hex digit(s)")
    else if escaped then
      if ch == 'u'.toUInt8 then stringBody start rest c.line c.col false 4 acc
      else if ch == 'x'.toUInt8 then stringBody start rest c.line c.col false 2 acc
      else if isSimpleEscape ch then stringBody start rest c.line c.col false 0 acc
      else .error (lexError start s!"unknown escape sequence: \\{textOfBytes [ch]}")
    else if ch == '"'.toUInt8 then .ok (c, acc)
    else stringBody start rest c.line c.col (ch == '\\'.toUInt8) 0 acc

/-- The number branch of `gettoken1`. -/
private def number (c : Cursor) : Except ParseError (Cursor × List UInt8 × TokenKind) :=
  let digits (c : Cursor) (acc : List UInt8) (p : UInt8 → Bool) := c.takeWhile (fun b _ => p b) acc
  let isAny (c : Cursor) (i : Nat) (a b : Char) := c.isAt i a || c.isAt i b
  let (c, acc, decimal) : Cursor × List UInt8 × Bool :=
    if c.isAt 0 '0' then
      let (c, acc) := c.take []
      if isAny c 0 'b' 'B' && c.test 1 Char8.isBinDigit then
        let (c, acc) := c.take acc
        let (c, acc) := digits c acc Char8.isBinDigit
        (c, acc, false)
      else if isAny c 0 'o' 'O' && c.test 1 Char8.isOctDigit then
        let (c, acc) := c.take acc
        let (c, acc) := digits c acc Char8.isOctDigit
        (c, acc, false)
      else if isAny c 0 'x' 'X' && c.test 1 Char8.isHexDigit then
        let (c, acc) := c.take acc
        let (c, acc) := digits c acc Char8.isHexDigit
        (c, acc, false)
      else
        let (c, acc) := digits c acc Char8.isDigit
        (c, acc, true)
    else
      let (c, acc) := digits c [] Char8.isDigit
      (c, acc, true)
  let isReal :=
    (decimal && ((c.isAt 0 '.' && !c.isAt 1 '.') || c.isAt 0 'p' || c.isAt 0 'e')) || c.isAt 0 'E'
  if !isReal then .ok (c, acc, .int)
  else
    let (c, acc) :=
      if c.isAt 0 '.' then
        let (c, acc) := c.take acc
        digits c acc Char8.isDigit
      else (c, acc)
    let precision : Except ParseError (Cursor × List UInt8) :=
      if c.isAt 0 'p' then
        let (c, acc) := c.take acc
        if c.test 0 Char8.isDigit then .ok (digits c acc Char8.isDigit)
        else .error (lexError c.pos "precision missing in floating point constant")
      else .ok (c, acc)
    match precision with
    | .error e => .error e
    | .ok (c, acc) =>
      if isAny c 0 'e' 'E' then
        let (c, acc) := c.take acc
        if (isAny c 0 '-' '+' && c.test 1 Char8.isDigit) || c.test 0 Char8.isDigit then
          let (c, acc) := c.take acc
          let (c, acc) := digits c acc Char8.isDigit
          .ok (c, acc, .real)
        else .error (lexError c.pos "exponent missing in floating point constant")
      else .ok (c, acc, .real)

/-! ## Operators (`recognize`) -/

private def isBytePrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a == b && isBytePrefix as bs

/-- The longest operator string that is a prefix of the input. -/
private def longestOperator (input : List UInt8) :
    List (List UInt8 × Entry) → Option (Nat × Entry) → Option (Nat × Entry)
  | [], best => best
  | (bytes, entry) :: rest, best =>
    let best :=
      if isBytePrefix bytes input then
        let n := bytes.length
        match best with
        | some (m, _) => if n > m then some (n, entry) else best
        | none => some (n, entry)
      else best
    longestOperator input rest best

/-! ## The token loop (`gettoken1`) -/

/-- The result of lexing a source unit. `tokens` ends with an end-of-file token,
unless lexing failed, in which case `error` says why and where it stopped. -/
structure Lexed where
  tokens : List Token
  error : Option ParseError := none
  deriving Inhabited

private def mkToken (kind : TokenKind) (text : String) (info : WordInfo)
    (start : Pos) (c : Cursor) : Token :=
  { kind, text, info, pos := start, stop := c.pos }

private def lexLoop (ops : List (List UInt8 × Entry)) :
    Nat → Cursor → List Token → Lexed
  | 0, c, acc => ⟨acc.reverse, some ⟨.fuel, c.pos, "lexer out of fuel"⟩⟩
  | fuel + 1, c, acc =>
    let fail (e : ParseError) : Lexed := ⟨acc.reverse, some e⟩
    let start := c.pos
    let emit (kind : TokenKind) (text : String) (info : WordInfo) (c' : Cursor) : Lexed :=
      lexLoop ops fuel c' (mkToken kind text info start c' :: acc)
    match c.input with
    | [] => ⟨(mkToken .word eofName (wordInfo eofName) start c :: acc).reverse, none⟩
    | ch :: rest =>
      let next (p : UInt8 → Bool) : Bool := match rest with
        | d :: _ => p d
        | [] => false
      let nextIs (x : Char) : Bool := next (· == x.toUInt8)
      if Char8.isWhite ch then lexLoop ops fuel c.skip acc
      else if ch == '\n'.toUInt8 then
        emit .word newlineName (wordInfo newlineName) c.skip
      else if (ch == '-'.toUInt8 && nextIs '-')
          || (ch == '#'.toUInt8 && c.line == 1 && c.col == 0 && nextIs '!') then
        let (c', _) := c.skip.skip.takeWhile (fun b _ => b != '\n'.toUInt8) []
        lexLoop ops fuel c' acc
      else if ch == '-'.toUInt8 && nextIs '*' then
        let c2 := c.skip.skip
        match skipBlockComment c2.input c2.line c2.col with
        | some c' => lexLoop ops fuel c' acc
        | none => fail (lexError start "EOF in block comment -* ... *- beginning here")
      else if Char8.startsMathOperator c.input then
        let (c', bytes) := Cursor.takeN (Char8.utf8Length ch) c []
        let (c', bytes) := if c'.isAt 0 '=' then c'.take bytes else (c', bytes)
        let text := textOfBytes bytes.reverse
        emit .word text (wordInfo text) c'
      else if Char8.isAlpha ch then
        let (c', bytes) := c.take []
        let (c', bytes) := c'.takeWhile
          (fun b r => Char8.isAlnum b && !Char8.startsMathOperator (b :: r)) bytes
        let text := textOfBytes bytes.reverse
        emit .word text (identifierInfo text) c'
      else if Char8.isDigit ch || (ch == '.'.toUInt8 && next Char8.isDigit) then
        match number c with
        | .error e => fail e
        | .ok (c', bytes, kind) => emit kind (textOfBytes bytes.reverse) wordDefault c'
      else if ch == '/'.toUInt8 && c.isAt 1 '/' && c.isAt 2 '/' then
        match slashStringBody start fuel c.skip.skip.skip ['"'.toUInt8] with
        | .error e => fail e
        | .ok (c', bytes) => emit .string (textOfBytes bytes.reverse) wordDefault c'
      else if ch == '"'.toUInt8 then
        let c1 := c.skip
        match stringBody start c1.input c1.line c1.col false 0 ['"'.toUInt8] with
        | .error e => fail e
        | .ok (c', bytes) => emit .string (textOfBytes bytes.reverse) wordDefault c'
      else
        match longestOperator c.input ops none with
        | some (n, entry) =>
          let (c', _) := Cursor.takeN n c []
          emit .word entry.name entry.info c'
        | none => fail (lexError start "invalid character")

/-- Lex a whole source unit, given as bytes. -/
def lexBytes (input : List UInt8) : Lexed :=
  -- every iteration consumes at least one byte
  lexLoop punctTable (input.length + 2) { input } []

def lex (source : String) : Lexed := lexBytes source.toUTF8.data.toList

end M2Core
