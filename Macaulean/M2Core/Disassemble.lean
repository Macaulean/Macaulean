import M2Core.Frontend

/-!
# Printing `Code`

The format of `tostring(Code)` in `d/debugging.dd` (1.26.06), which
`disassemble` shows, with these differences:

* global and thread references print the symbol's name, not its frame slot
  (`(global-fetch x)`);
* frame IDs are left out, and `for` shows its `framesize`;
* `parallel-assign` has balanced parentheses (`d/` prints `(parallel-assign (`);
* a real literal prints as `(real mantissa exponent precision)`.
-/

namespace M2Core

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- `present` of `d/stdio.d`, on bytes. -/
private def presentByte (c : UInt8) : List UInt8 :=
  let esc (x : Char) : List UInt8 := [0x5C, x.toUInt8]
  if c == 8 then esc 'b'
  else if c == 12 then esc 'f'
  else if c == 10 then esc 'n'
  else if c == 13 then esc 'r'
  else if c == 9 then esc 't'
  else if c < 32 then
    [0x5C, 'u'.toUInt8, '0'.toUInt8, '0'.toUInt8,
      (hexDigit (c.toNat / 16)).toUInt8, (hexDigit (c.toNat % 16)).toUInt8]
  else if c == 0x22 || c == 0x5C then [0x5C, c]
  else [c]

private def presentBytes (b : ByteArray) : String :=
  textOfBytes (b.data.toList.flatMap presentByte)

mutual

/-- Output chunks are collected in reverse. -/
private def emit : Code → List String → List String
  | .null, o => "(null)" :: o
  | .realLit r _, o => s!"(real {r.mantissa} {r.exponent} {r.precision})" :: o
  | .integer n _, o => toString n :: o
  | .string b _, o => "\"" :: presentBytes b :: "\"" :: o
  | .globalRef s _, o => ")" :: s.name :: "(global-fetch " :: o
  | .threadRef s _, o => ")" :: s.name :: "(thread-fetch " :: o
  | .localRef depth index _, o => s!"(local-fetch {index} {depth})" :: o
  | .globalAssign s r _, o => ")" :: emit r (" " :: s.name :: "(global-assign " :: o)
  | .localAssign depth index r _, o => ")" :: emit r (s!"(local-assign {index} {depth} " :: o)
  | .globalSymbol s _, o => ")" :: s.name :: "(global " :: o
  | .threadSymbol s _, o => ")" :: s.name :: "(thread " :: o
  | .localSymbol depth s _, o => s!"(local {s.name} nestingDepth: {depth})" :: o
  | .parallelAssign colon lhs r _, o =>
    let o := s!"(parallel-assign {if colon then ":=" else "="} (" :: o
    ")" :: emit r (") " :: emitList lhs o)
  | .augmentedAssign s l r _, o =>
    ")" :: emit r (" " :: emit l (" " :: s.name :: "(augmented-assign " :: o))
  | .unary s r _, o => ")" :: emit r (" " :: s.name :: "(1-OP " :: o)
  | .binary s l r _, o => ")" :: emit r (" " :: emit l (" " :: s.name :: "(2-OP " :: o))
  | .ternary f a b c _, o =>
    ")" :: emit c (" " :: emit b (" " :: emit a (" " :: f.name :: "(3-OP " :: o)))
  | .multary f args _, o => ")" :: emitList args (" " :: f.name :: "(OP " :: o)
  | .adjacent a b _, o => ")" :: emit b (" " :: emit a ("(adjacent " :: o))
  | .sequence l _, o => ")" :: emitList l ("(sequence " :: o)
  | .list l _, o => ")" :: emitList l ("(list " :: o)
  | .array l _, o => ")" :: emitList l ("(array " :: o)
  | .angleBarList l _, o => ")" :: emitList l ("(angleBarList " :: o)
  | .semi l _, o => ")" :: emitList l ("(semi " :: o)
  | .new_ c _, o => ")" :: emit c ("(new " :: o)
  | .newFrom c f _, o => ")" :: emit f (" from: " :: emit c ("(new " :: o))
  | .newOf c p _, o => ")" :: emit p (" of: " :: emit c ("(new " :: o))
  | .newOfFrom c p f _, o => ")" :: emit f (" from: " :: emit p (" of: " :: emit c ("(new " :: o)))
  | .ifThen p t e _, o => ")" :: emit e (" else: " :: emit t (" then: " :: emit p ("(if " :: o)))
  | .whileDo p d _, o => ")" :: emit d (" do: " :: emit p ("(while " :: o))
  | .whileList p l _, o => ")" :: emit l (" list: " :: emit p ("(while " :: o))
  | .whileListDo p l d _, o => ")" :: emit d (" do: " :: emit l (" list: " :: emit p ("(while " :: o)))
  | .forLoop i f t w l d _ framesize _, o =>
    let o := emit i (s!"(for framesize: {framesize} in: " :: o)
    let o := emit f (" from: " :: o)
    let o := emit t (" to: " :: o)
    let o := emit w (" when: " :: o)
    let o := emit l (" list: " :: o)
    ")" :: emit d (" do: " :: o)
  | .tryCode c t e d _ framesize _, o =>
    let o := emit c (s!"(try framesize: {framesize} code: " :: o)
    let o := emit t (" then: " :: o)
    let o := emit e (" else: " :: o)
    ")" :: emit d (" do: " :: o)
  | .catchCode c _, o => ")" :: emit c ("(catch " :: o)
  | .function body desc _ _, o =>
    ")" :: emit body
      (s!"(function restargs: {desc.restargs} numparms: {desc.numparms} \
        framesize: {desc.framesize} " :: o)
  | .error m _, o => ")" :: "\"" :: m :: "(error \"" :: o

/-- The elements separated by spaces. -/
private def emitList : List Code → List String → List String
  | [], o => o
  | [c], o => emit c o
  | c :: rest, o => emitList rest (" " :: emit c o)

end

def Code.disassemble (c : Code) : String := String.join (emit c []).reverse

instance : ToString Code := ⟨Code.disassemble⟩

/-- The slot names of a scope, e.g. `frame x y`, or `frame` if it has no slots. -/
def DictState.describeScope (s : DictState) (d : DictId) : String :=
  " ".intercalate ("frame" :: s.slotNames d)

/-- A bound unit: for each statement its code, then the frames it created (slot
names in order) and any warnings; then the file frame and the errors. -/
def BoundUnit.render (u : BoundUnit) : String :=
  let statement (b : BoundStatement) : List String :=
    [b.code.disassemble ++ (if b.statement.semicolon then " ;" else "")]
    ++ b.scopes.map (fun d => "  " ++ u.dicts.describeScope d)
    ++ b.warnings.map (fun w => s!"  warning {w.pos}: {w.message}")
  let file :=
    if u.dicts.slotNames u.scope == [] then []
    else ["file " ++ u.dicts.describeScope u.scope]
  let errors := if u.bindErrors.isEmpty then u.error.toList else u.bindErrors
  let error :=
    u.failedWarnings.map (fun w => s!"  warning {w.pos}: {w.message}")
    ++ errors.map (fun e => s!"{e.cls.name} error {e.pos}: {e.message}")
  String.join ((u.statements.flatMap statement ++ file ++ error).map (· ++ "\n"))

end M2Core
