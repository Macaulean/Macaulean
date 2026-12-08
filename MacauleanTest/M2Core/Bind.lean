import Lean.Elab.Command
import M2Core

/-!
# M2Core binder: stage programs, tables and the dictionary operations

Each `programs/m1/bind/*.m2` is bound in the dictionary state of a session after
Core's synonyms, and compared with its `.expected` file: for each statement its
code (`M2Core/Disassemble.lean`), then the frames it created with their slot
names, and warnings; at the end the file's frame and the errors. To accept new
output, run `lake exe m2core-parse --code FILE.m2 > FILE.expected` and review
the diff.

`scripts/m2core/diff_binding.py` compares the binder with a real Macaulay2.
-/

namespace MacauleanTest.M2CoreBind
open _root_.M2Core Lean Elab Command

elab "check_bind_programs " dir:str : command => do
  let here := System.FilePath.mk (← getFileName)
  let some parent := here.parent | throwError "no parent folder"
  let folder := parent / dir.getString
  let entries ← folder.readDir
  let programs := (entries.filterMap fun e =>
    if e.fileName.endsWith ".m2" then some e.path else none).qsort (·.toString < ·.toString)
  if programs.isEmpty then throwError "no programs in {folder}"
  for program in programs do
    let expected ← IO.FS.readFile (program.withExtension "expected")
    let bytes := (← IO.FS.readBinFile program).data.toList
    let reader := (Reader.ofBytes bytes).withSynonyms coreSynonyms
    let actual := (bindUnit .bootWithCoreSynonyms program.toString reader).render
    if actual != expected then
      logError m!"{program}\n--- expected\n{expected}\n--- got\n{actual}"
  logInfo m!"checked {programs.size} programs"

/-- info: checked 25 programs -/
#guard_msgs in
check_bind_programs "programs/m1/bind"

/-! ## The generated boot dictionary -/

private def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

#guard bootEntries.length == bootEntryCount
#guard bootEntries.all fun e => e.key == nameKey e.name
#guard increasing (bootEntries.map (·.key))

/-- The keywords scraped from `d/binding.d` are the words of the parser's table
(without the newline, which `d/` makes no symbol for). -/
private def keywordNames : List String :=
  (bootEntries.filter (·.kind == .keyword)).map (·.name)

#guard (wordTable.map (·.name)).all fun w => w == newlineName || keywordNames.contains w
#guard keywordNames.all fun w => (wordTable.map (·.name)).contains w
#guard augmentedAssignmentOperators.all keywordNames.contains

private def info (name : String) : Option (Bool × Bool) :=
  (DictState.boot.lookupGlobal name).map fun i => (i.isProtected, i.ref.thread)

#guard info "simpleLoad" == some (true, false)
#guard info "end" == some (true, false)
#guard info "dictionaryPath" == some (false, false)
#guard info "debugLevel" == some (false, true)
#guard info "select" == some (false, false)
#guard info "print" == none              -- defined by Core

/-! ## Literals are bytes -/

private def stringBytes (source : String) : List (List UInt8) :=
  (bindSource source).statements.filterMap fun s =>
    match s.code with
    | .string b _ => some b.data.toList
    | _ => none

#guard stringBytes "\"a\\x41\\101\\1z\\0123\"" == [[97, 65, 65, 1, 122, 10, 51]]
#guard stringBytes "\"\\u00e9é\"" == [[0xC3, 0xA9, 0xC3, 0xA9]]
#guard stringBytes "\"\\ud83d\\ude00\"" == [[0xF0, 0x9F, 0x98, 0x80]]
#guard stringBytes "\"\\u00e9\\ud83dq\"" == [[0xC3, 0xA9, 0xED, 0xA0, 0xBD, 113]]

private def roundTrips (bs : List UInt8) : Bool := bytesOfText (textOfBytes bs) == bs

#guard (List.range 256).all fun n => roundTrips [UInt8.ofNat n]
#guard roundTrips ((List.range 256).map UInt8.ofNat)
-- the encoding of the character that stands for a stray byte
#guard roundTrips [0xEF, 0x9C, 0x80, 0xEF, 0x9F, 0xBF, 0x80]

/-! ## Positions -/

private def spansAgree (source : String) : Bool :=
  (parseSource source).statements.all fun s =>
    let b := bindStatement .boot (DictState.boot.newFileDictionary).1 "f" s.tree
    (convertTree ⟨b.dicts, "f"⟩ b.tree).span == s.tree.span

#guard spansAgree "f x + -y!; (a, b) := {1, ,2}; for i to 3 list i do (i;); new T of U from V
  x -> try x then 1 else 2; if a then b else c; while a list b do c; symbol x; T.x = ()"

/-! ## The dictionary state -/

private def run (s : DictState) (source : String) : DictState × List String :=
  let u := bindSource source s
  (u.dicts, u.statements.map (·.code.disassemble) ++ u.bindErrors.map (·.message))

private def dictOf (s : DictState) (name : String) : List Bool :=
  s.dictionaryPath.map fun d => (s.entries d).any (·.1 == name)

/-- New globals go to the first unprotected dictionary of `dictionaryPath`, and
lookups search it in order. -/
private def pathExample : Option (List Bool × List Bool × List Bool × Bool) := do
  let (d, s) := DictState.boot.newGlobalDictionary
  let s ← (s.setDictionaryPath [d, rootDictId]).toOption
  let (s, _) := run s "fresh = 1"
  let first := dictOf s "fresh"
  let s ← (s.protectDictionary d).toOption
  let (s, _) := run s "fresh2 = 1"
  let second := dictOf s "fresh2"
  -- the keywords stay visible
  let (s, _) := run s "x := 1 + 2"
  let third := dictOf s "x"
  -- the last visible unprotected dictionary cannot be protected
  return (first, second, third, (s.protectDictionary rootDictId).toOption.isNone)

#guard pathExample == some ([true, false], [false, true], [false, false], true)

#guard (DictState.boot.setDictionaryPath []).toOption.isNone
#guard (DictState.boot.setDictionaryPath [rootDictId, rootDictId]).toOption.isNone
#guard
  let (d, s) := DictState.boot.newFileDictionary
  (s.setDictionaryPath [d, rootDictId]).toOption.isNone

/-- A synonym is the same symbol under another name, so it allows what the
operator allows. -/
private def synonymExample : List String :=
  let s := DictState.boot.withSynonymSymbols [("⊗", "**")]
  let u := bindUnit s "f" ((Reader.ofString "A ⊗ B := f").withSynonyms
    [("⊗", wordInfo "**")])
  u.statements.map (·.code.disassemble)

#guard synonymExample == ["(OP := (global **) (global-fetch A) (global-fetch B) (global-fetch f))"]

/-- `flagLookup` makes the next use an error. -/
private def flagExample : List String :=
  let (s, _) := run .boot "zz = 1"
  match s.lookupGlobal "zz" with
  | some i => (run (s.flagLookup i.ref.id).2 "zz").2
  | none => []

#guard flagExample == ["flagged symbol encountered"]

-- a statement that fails to bind still leaves the symbols it made
#guard
  let (s, out) := run .boot "(newName, 1 = 2)"
  out == ["expected a symbol to left of '='"] && (s.lookupGlobal "newName").isSome

/-! ## The binder runs in the kernel

Each example builds the boot dictionary, lexes, parses, binds and converts. -/

example : (bindSource "x -> x + 1").render =
    "(function restargs: true numparms: 1 framesize: 1 (2-OP + (local-fetch 0 0) 1))\n\
     \x20 frame x\n" := by
  decide +kernel

example : (bindSource "make = () -> (n := 0; () -> (n = n+1; n)); c = make(); c()").error
    = none := by
  decide +kernel

end MacauleanTest.M2CoreBind
