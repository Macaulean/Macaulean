import M2Core.Syntax
import M2Core.NatMap

/-!
# Dictionaries and symbols (`d/binding.d`, `d/expr.d`)

`DictState` is the part of the interpreter state that the binder reads and
changes: every symbol, every dictionary, and the head of `dictionaryPath`. All
operations are pure functions of it, so an evaluator in any monad can keep it in
its state and call the binder one statement at a time.

Symbols and dictionaries are identified by numbers. Values are *not* here: the
binder only hands out frame slots.

## What the evaluator must know

* A slot of the global frame that was never assigned holds the symbol closure of
  `globalSlots[slot]` (what `makeSymbol` stores), unless D registered a value for
  it. `globalSlots` records every global symbol ever created.
* A local dictionary with `framesize = 0` that is `transient` (a function with no
  parameters and no locals) has **no frame at run time**; nesting depths in the
  code do not count it.
* A file's static dictionary has one frame, which grows as statements are bound.
-/

namespace M2Core

abbrev SymbolId := Nat
abbrev DictId := Nat

/-- A symbol table entry. -/
structure SymbolInfo where
  ref : SymRef
  isProtected : Bool := false
  /-- set by `flagLookup`: using the symbol is an error -/
  flagLookup : Bool := false
  /-- where the symbol was created; `none` for built-ins (`dummyPosition`) -/
  position : Option (String × Pos) := none
  deriving Repr, Inhabited

/-- `Dictionary` of `d/parse.d`. -/
structure Dictionary where
  /-- 0 for global dictionaries -/
  frameID : Nat
  /-- the number of slots; stays 0 for global dictionaries -/
  framesize : Nat := 0
  /-- whether there can be several frames: functions, loops, `except` -/
  transient : Bool := false
  isProtected : Bool := false
  localCreationAllowed : Bool := false
  /-- `outerDictionary`; `none` where `d/` points to itself -/
  outer : Option DictId := none
  /-- `nameKey` of a name to that name and its symbol -/
  table : NatMap (String × SymbolId) := .leaf
  /-- the symbols of a local frame, the highest slot first -/
  slots : List SymbolId := []
  deriving Inhabited

/-- The dictionary `d/` registers everything in. -/
def rootDictId : DictId := 0

structure DictState where
  symbols : NatMap SymbolInfo := .leaf
  dicts : NatMap Dictionary := .leaf
  /-- the first dictionary of `dictionaryPath` (`globalDictionary`) -/
  globalDict : DictId := rootDictId
  nextSymbol : SymbolId := 0
  nextDict : DictId := 0
  /-- `numLocalDictionaries`; 0 is the global frame, 1 the thread frame -/
  nextFrameID : Nat := 2
  globalFramesize : Nat := 0
  threadFramesize : Nat := 0
  /-- global frame slot to symbol -/
  globalSlots : NatMap SymbolId := .leaf
  /-- thread frame slot to symbol -/
  threadSlots : NatMap SymbolId := .leaf
  /-- frame ID to local dictionary (`getLocalDictionary`) -/
  frameDicts : NatMap DictId := .leaf
  deriving Inhabited

namespace DictState

def dict (s : DictState) (d : DictId) : Dictionary :=
  (s.dicts.find? d).getD { frameID := 0 }

def symbol? (s : DictState) (i : SymbolId) : Option SymbolInfo := s.symbols.find? i

/-- Walk `d` and its outer dictionaries. The fuel bounds the chain, which never
holds a dictionary twice. -/
private def lookupChain (s : DictState) (key : Nat) : Nat → DictId → Option SymbolId
  | 0, _ => none
  | fuel + 1, d =>
    let dict := s.dict d
    match dict.table.find? key with
    | some (_, i) => some i
    | none =>
      match dict.outer with
      | some o => lookupChain s key fuel o
      | none => none

/-- `lookup(word, table)`: one dictionary only. -/
def lookupHere (s : DictState) (key : Nat) (d : DictId) : Option SymbolInfo :=
  ((s.dict d).table.find? key).bind fun (_, i) => s.symbol? i

/-- `lookup(word, d)`: `d` and the dictionaries around it, then `dictionaryPath`. -/
def lookupFrom (s : DictState) (key : Nat) (d : DictId) : Option SymbolInfo :=
  let found := match lookupChain s key (s.nextDict + 1) d with
    | some i => some i
    | none => lookupChain s key (s.nextDict + 1) s.globalDict
  found.bind s.symbol?

/-- `globalLookup` by name: what the name means along `dictionaryPath`. -/
def lookupGlobal (s : DictState) (name : String) : Option SymbolInfo :=
  (lookupChain s (nameKey name) (s.nextDict + 1) s.globalDict).bind s.symbol?

/-- The first dictionary from `d` outward that accepts new symbols. -/
private def unprotected (s : DictState) : Nat → DictId → DictId
  | 0, d => d
  | fuel + 1, d =>
    let dict := s.dict d
    if !dict.isProtected then d
    else match dict.outer with
      | some o => unprotected s fuel o
      | none => d

/-- `makeEntry`: a new symbol in `d` (or, if `d` is protected, further out),
hiding any symbol of the same name there. -/
def makeSymbol (s : DictState) (name : String) (position : Option (String × Pos))
    (d : DictId) (thread : Bool := false) : SymbolInfo × DictState :=
  let d := unprotected s (s.nextDict + 1) d
  let dict := s.dict d
  let isGlobal := dict.frameID == 0
  let index :=
    if !isGlobal then dict.framesize
    else if thread then s.threadFramesize
    else s.globalFramesize
  let id := s.nextSymbol
  let info : SymbolInfo :=
    { ref := ⟨id, name, dict.frameID, index, thread⟩, position }
  let dict := { dict with
    framesize := if isGlobal then dict.framesize else dict.framesize + 1
    slots := if isGlobal then dict.slots else id :: dict.slots
    table := dict.table.insert (nameKey name) (name, id) }
  let s := { s with
    symbols := s.symbols.insert id info
    dicts := s.dicts.insert d dict
    nextSymbol := id + 1 }
  let s :=
    if !isGlobal then s
    else if thread then
      { s with threadFramesize := index + 1, threadSlots := s.threadSlots.insert index id }
    else
      { s with globalFramesize := index + 1, globalSlots := s.globalSlots.insert index id }
  (info, s)

private def addDict (s : DictState) (d : Dictionary) : DictId × DictState :=
  let id := s.nextDict
  let frameDicts := if d.frameID == 0 then s.frameDicts else s.frameDicts.insert d.frameID id
  (id, { s with dicts := s.dicts.insert id d, nextDict := id + 1, frameDicts })

/-- `newGlobalDictionary` (`new Dictionary`). -/
def newGlobalDictionary (s : DictState) : DictId × DictState :=
  addDict s { frameID := 0 }

/-- `newLocalDictionary`: the scope of a function, `for` or `except`. -/
def newLocalDictionary (s : DictState) (outer : DictId) : DictId × DictState :=
  let frameID := s.nextFrameID
  addDict { s with nextFrameID := frameID + 1 }
    { frameID, transient := true, outer := some outer }

/-- `newStaticLocalDictionary`: the scope of a file, a string being evaluated or
the top level. Its outer dictionary is itself, so lookups go on to
`dictionaryPath`. -/
def newFileDictionary (s : DictState) : DictId × DictState :=
  let frameID := s.nextFrameID
  addDict { s with nextFrameID := frameID + 1 } { frameID }

/-- `dictionaryDepth`, then the entries of `dictionaryPath`. -/
private def chain (s : DictState) : Nat → DictId → List DictId
  | 0, d => [d]
  | fuel + 1, d =>
    match (s.dict d).outer with
    | some o => d :: chain s fuel o
    | none => [d]

def dictionaryPath (s : DictState) : List DictId := chain s (s.nextDict + 1) s.globalDict

private def link (s : DictState) : List DictId → DictState
  | [] => s
  | [d] => { s with dicts := s.dicts.modify d fun x => { x with outer := none } }
  | d :: next :: rest =>
    link { s with dicts := s.dicts.modify d fun x => { x with outer := some next } }
      (next :: rest)

private def hasDuplicate : List DictId → Bool
  | [] => false
  | d :: rest => rest.contains d || hasDuplicate rest

/-- Assigning `dictionaryPath` (`d/actors5.d`). The error is the "expected …" text
of M2's `WrongArg`. -/
def setDictionaryPath (s : DictState) (path : List DictId) : Except String DictState :=
  match path with
  | [] => .error "a nonempty list of dictionaries"
  | first :: _ =>
    if path.any (fun d => (s.dict d).frameID != 0 || (s.dict d).transient) then
      .error "a list of global dictionaries"
    else if hasDuplicate path then .error "a list of dictionaries with no duplicate entries"
    else if path.all (fun d => (s.dict d).isProtected) then
      .error "a list of dictionaries, not all protected"
    else .ok { link s path with globalDict := first }

/-- `protect` of a dictionary (`d/actors2.dd`). -/
def protectDictionary (s : DictState) (d : DictId) : Except String DictState :=
  if s.dictionaryPath.all (fun t => t == d || (s.dict t).isProtected) then
    .error "tried to protect last remaining visible dictionary"
  else .ok { s with dicts := s.dicts.modify d fun x => { x with isProtected := true } }

def protectSymbol (s : DictState) (i : SymbolId) : DictState :=
  { s with symbols := s.symbols.modify i fun x => { x with isProtected := true } }

/-- `flagLookup`: toggle, and return the new setting. -/
def flagLookup (s : DictState) (i : SymbolId) : Bool × DictState :=
  let flag := !((s.symbol? i).map (·.flagLookup)).getD false
  (flag, { s with symbols := s.symbols.modify i fun x => { x with flagLookup := flag } })

/-- `d#name = symbol` (`storeInDictionary`, `d/evaluate.d`): enter an existing
symbol under another name. This is how `export` makes synonyms. -/
def insertAlias (s : DictState) (d : DictId) (name : String) (i : SymbolId) :
    Except String DictState :=
  let dict := s.dict d
  if dict.isProtected then .error "attempted to create symbol in protected dictionary"
  else if dict.table.contains (nameKey name) then .error s!"symbol already exists: {name}"
  else .ok { s with
    dicts := s.dicts.insert d { dict with table := dict.table.insert (nameKey name) (name, i) } }

/-- The names and symbols of a dictionary, in `nameKey` order. -/
def entries (s : DictState) (d : DictId) : List (String × SymbolId) :=
  (s.dict d).table.toList.map (·.2)

/-- The names of a local frame by slot, lowest first. -/
def slotNames (s : DictState) (d : DictId) : List String :=
  (s.dict d).slots.reverse.map fun i => ((s.symbol? i).map (·.ref.name)).getD "?"

end DictState

end M2Core
