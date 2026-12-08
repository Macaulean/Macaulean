import M2Core.Dictionary
import M2Core.Words
import M2Core.BootNames

/-!
# The boot dictionary

`DictState.boot` is the state when `startup.m2` begins to run: one global
dictionary (`Macaulay2Dictionary`) holding every symbol that `d/` creates. The
names that `startup.m2` and Core define are not here; running (or binding) those
files creates them.
-/

namespace M2Core

private structure BootBuild where
  id : Nat := 0
  globalSlot : Nat := 0
  threadSlot : Nat := 0
  -- all in decreasing order
  symbols : List (Nat × SymbolInfo) := []
  table : List (Nat × (String × SymbolId)) := []
  globalSlots : List (Nat × SymbolId) := []
  threadSlots : List (Nat × SymbolId) := []

private def BootBuild.add (b : BootBuild) (e : BootEntry) : BootBuild :=
  let thread := e.kind == .threadVariable
  let index := if thread then b.threadSlot else b.globalSlot
  let info : SymbolInfo :=
    { ref := ⟨b.id, e.name, 0, index, thread⟩, isProtected := e.isProtected }
  { id := b.id + 1
    globalSlot := if thread then b.globalSlot else b.globalSlot + 1
    threadSlot := if thread then b.threadSlot + 1 else b.threadSlot
    symbols := (b.id, info) :: b.symbols
    table := (e.key, (e.name, b.id)) :: b.table
    globalSlots := if thread then b.globalSlots else (index, b.id) :: b.globalSlots
    threadSlots := if thread then (index, b.id) :: b.threadSlots else b.threadSlots }

private def DictState.ofBoot (entries : List BootEntry) : DictState :=
  let b := entries.foldl BootBuild.add {}
  let root : Dictionary := { frameID := 0, table := .ofSorted b.id b.table.reverse }
  { symbols := .ofSorted b.id b.symbols.reverse
    dicts := .insert rootDictId root .leaf
    nextSymbol := b.id
    nextDict := rootDictId + 1
    globalFramesize := b.globalSlot
    threadFramesize := b.threadSlot
    globalSlots := .ofSorted b.globalSlot b.globalSlots.reverse
    threadSlots := .ofSorted b.threadSlot b.threadSlots.reverse }

def DictState.boot : DictState := .ofBoot bootEntries

/-- Give existing global symbols the further names `names` (pairs of new name and
existing one), as `export {"→" => "->"}` does. Pairs whose target is missing or
whose new name exists are skipped. -/
def DictState.withSynonymSymbols (s : DictState) (names : List (String × String)) : DictState :=
  names.foldl (init := s) fun s (alias_, target) =>
    match s.lookupGlobal target with
    | some info =>
      match s.insertAlias s.globalDict alias_ info.ref.id with
      | .ok s => s
      | .error _ => s
    | none => s

/-- The boot state with the synonyms that `m2/exports.m2` exports, for binding
files that are read after Core has loaded. -/
def DictState.bootWithCoreSynonyms : DictState :=
  DictState.boot.withSynonymSymbols coreSynonymNames

end M2Core
