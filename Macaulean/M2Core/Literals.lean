import M2Core.Lexer

/-!
# Literals (`d/parser.d`: `parseInt`, `parseString`, `parseRR`)

Each takes the bytes of a token as the lexer produced it. Macaulay2 strings are
byte strings, so string values are `ByteArray`s.
-/

namespace M2Core

private def digitValue (c : UInt8) : Nat :=
  if Char8.isDigit c then c.toNat - '0'.toNat
  else if 'a'.toUInt8 ≤ c && c ≤ 'f'.toUInt8 then c.toNat - 'a'.toNat + 10
  else if 'A'.toUInt8 ≤ c && c ≤ 'F'.toUInt8 then c.toNat - 'A'.toNat + 10
  else 0

private def digits (base : Nat) (bs : List UInt8) : Nat :=
  bs.foldl (fun n c => base * n + digitValue c) 0

/-- `parseInt`: an integer literal in base 2, 8, 10 or 16. -/
def parseInteger (bs : List UInt8) : Nat :=
  match bs with
  | 0x30 :: p :: rest =>
    if p == 'b'.toUInt8 || p == 'B'.toUInt8 then digits 2 rest
    else if p == 'o'.toUInt8 || p == 'O'.toUInt8 then digits 8 rest
    else if p == 'x'.toUInt8 || p == 'X'.toUInt8 then digits 16 rest
    else digits 10 bs
  | _ => digits 10 bs

/-- A `\uHHHH` escape at the start: its value and what follows. -/
private def unicodeEscape : List UInt8 → Option (Nat × List UInt8)
  | 0x5C :: 0x75 :: a :: b :: c :: d :: rest => some (digits 16 [a, b, c, d], rest)
  | _ => none

/-- Up to `n` more octal digits: the value and what follows. -/
private def octal : Nat → Nat → List UInt8 → Nat × List UInt8
  | n + 1, value, c :: rest =>
    if Char8.isOctDigit c then octal n (8 * value + digitValue c) rest else (value, c :: rest)
  | _, value, bs => (value, bs)

private def simpleEscape (c : UInt8) : UInt8 :=
  if c == 'n'.toUInt8 then 10
  else if c == 'r'.toUInt8 then 13
  else if c == 'a'.toUInt8 then 7
  else if c == 'b'.toUInt8 then 8
  else if c == 't'.toUInt8 then 9
  else if c == 'v'.toUInt8 then 11
  else if c == 'f'.toUInt8 then 12
  else if c == 'e'.toUInt8 || c == 'E'.toUInt8 then 27
  else c      -- `"`, `\`, and anything the lexer would have rejected

/-- The body of `parseString`, from just after the opening quote; `acc` is
reversed. The fuel counts bytes. -/
private def stringValue : Nat → List UInt8 → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, c :: rest, acc =>
    if c == 0x22 then acc.reverse                  -- the closing quote
    else if c != 0x5C then stringValue fuel rest (c :: acc)
    else
      match unicodeEscape (c :: rest) with
      | some (n, after) =>
        -- a high surrogate followed by a low one makes one character
        let pair : Option (Nat × List UInt8) :=
          if 0xD800 ≤ n && n ≤ 0xDBFF then
            match unicodeEscape after with
            | some (lo, after') =>
              if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                some (0x10000 + 0x400 * (n - 0xD800) + (lo - 0xDC00), after')
              else none
            | none => none
          else none
        let (n, after) := pair.getD (n, after)
        stringValue fuel after ((utf8Bytes n).reverse ++ acc)
      | none =>
        match rest with
        | [] => acc.reverse
        | e :: rest =>
          if e == 'x'.toUInt8 then
            stringValue fuel (rest.drop 2) (UInt8.ofNat (digits 16 (rest.take 2)) :: acc)
          else if Char8.isOctDigit e then
            let (n, after) := octal 2 (digitValue e) rest
            stringValue fuel after (UInt8.ofNat n :: acc)
          else stringValue fuel rest (simpleEscape e :: acc)

/-- `parseString`: the bytes a quoted string token (quotes included) denotes. -/
def parseStringLit (bs : List UInt8) : ByteArray :=
  ⟨(stringValue bs.length (bs.drop 1) []).toArray⟩

/-- A real literal, kept exactly: the number `mantissa * 10^exponent`, to be
rounded to `precision` bits (`mpfr_set_str` with `MPFR_RNDN`). -/
structure RealLit where
  mantissa : Nat
  exponent : Int
  precision : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `defaultPrecision` -/
def defaultPrecision : Nat := 53

/-- Split off the `p<digits>` clauses as `parseRR` does: the rest, and the
precision (the last clause wins). -/
private def splitPrecision : List UInt8 → Bool → Nat → List UInt8 → List UInt8 × Nat
  | [], _, prec, acc => (acc.reverse, prec)
  | c :: rest, inPrec, prec, acc =>
    if c == 'p'.toUInt8 then splitPrecision rest true 0 acc
    else if inPrec && Char8.isDigit c then splitPrecision rest true (10 * prec + digitValue c) acc
    else splitPrecision rest false prec (c :: acc)

/-- The leading decimal digits, and the rest. -/
private def spanDigits : List UInt8 → List UInt8 → List UInt8 × List UInt8
  | [], acc => (acc.reverse, [])
  | c :: rest, acc =>
    if Char8.isDigit c then spanDigits rest (c :: acc) else (acc.reverse, c :: rest)

/-- `parseRR`: `none` if the precision does not fit in a machine word. -/
def parseRealLit (bs : List UInt8) : Option RealLit :=
  let (body, precision) := splitPrecision bs false defaultPrecision []
  if precision ≥ 2 ^ 64 then none
  else
    let (whole, rest) := spanDigits body []
    let (frac, rest) := match rest with
      | 0x2E :: rest => spanDigits rest []
      | _ => ([], rest)
    let (exp, rest) : Int × List UInt8 := match rest with
      | e :: rest' =>
        if e == 'e'.toUInt8 || e == 'E'.toUInt8 then
          let (negative, rest') := match rest' with
            | 0x2D :: r => (true, r)
            | 0x2B :: r => (false, r)
            | _ => (false, rest')
          let (ds, rest') := spanDigits rest' []
          let n : Int := Int.ofNat (digits 10 ds)
          (if negative then -n else n, rest')
        else (0, rest)
      | [] => (0, [])
    -- what `mpfr_set_str` does not read as base 10 (`0b1E5`) leaves the value 0
    if !rest.isEmpty then some ⟨0, 0, precision⟩
    else some ⟨digits 10 (whole ++ frac), exp - Int.ofNat frac.length, precision⟩

end M2Core
