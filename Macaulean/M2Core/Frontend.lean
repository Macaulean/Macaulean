import M2Core.Parser
import M2Core.Binder
import M2Core.Convert
import M2Core.Boot

/-!
# Binding statements, one at a time

`bindStatement` is the binding and conversion part of one `readeval4` step: a
pure function from the dictionary state to a new state and either the code or the
bind errors. The state is changed even when there are errors. An evaluator keeps
`DictState` in its own state, calls this for each statement it reads, runs the
code (which may add dictionaries, change `dictionaryPath`, …), and goes on.

`bindUnit` reads and binds a whole source unit without evaluating anything, the
way the parse harness does.
-/

namespace M2Core

structure Bound where
  dicts : DictState
  /-- the code, if there were no bind errors -/
  code : Option Code
  /-- the tree with its binding annotations -/
  tree : ParseTree
  errors : List ParseError
  warnings : List ParseError
  deriving Inhabited

/-- Bind and convert one top-level statement in the scope `scope` (normally the
file's static dictionary, from `DictState.newFileDictionary`). -/
def bindStatement (dicts : DictState) (scope : DictId) (file : String) (tree : ParseTree) :
    Bound :=
  let (tree, s) := (bindTree tree scope .expr).run { dicts, file }
  let errors := s.errors.reverse
  { dicts := s.dicts
    code := if errors.isEmpty then some (convert ⟨s.dicts, file⟩ tree) else none
    tree, errors
    warnings := s.warnings.reverse }

/-- A statement that has been read and bound. -/
structure BoundStatement where
  statement : Reader.Statement
  code : Code
  warnings : List ParseError
  /-- the scopes that binding this statement created, outermost first -/
  scopes : List DictId
  deriving Inhabited

structure BoundUnit where
  statements : List BoundStatement
  dicts : DictState
  /-- the file's static dictionary -/
  scope : DictId
  /-- the first parse or bind error; `cls` says which -/
  error : Option ParseError := none
  /-- all messages of the statement that failed to bind (`d/` prints each) -/
  bindErrors : List ParseError := []
  failedWarnings : List ParseError := []
  errorStatement : Option Pos := none
  stoppedAtEnd : Bool := false
  deriving Inhabited

private def scopesBetween (first last : DictId) : List DictId :=
  (List.range (last - first)).map (first + ·)

private def bindAll (file : String) (scope : DictId) (stopAtEnd : Bool) :
    Nat → Reader → DictState → List BoundStatement → BoundUnit
  | 0, _, dicts, acc =>
    { statements := acc.reverse, dicts, scope
      error := some ⟨.fuel, ⟨0, 0⟩, "reader out of fuel"⟩ }
  | fuel + 1, r, dicts, acc =>
    match r.next with
    | .eof => { statements := acc.reverse, dicts, scope }
    | .error e =>
      { statements := acc.reverse, dicts, scope, error := some e, errorStatement := r.nextStart }
    | .statement s rest =>
      let b := bindStatement dicts scope file s.tree
      match b.code with
      | none =>
        { statements := acc.reverse, dicts := b.dicts, scope, error := b.errors.head?
          bindErrors := b.errors, failedWarnings := b.warnings, errorStatement := r.nextStart }
      | some code =>
        let bound : BoundStatement :=
          ⟨s, code, b.warnings, scopesBetween dicts.nextDict b.dicts.nextDict⟩
        if stopAtEnd && s.isEnd then
          { statements := (bound :: acc).reverse, dicts := b.dicts, scope, stoppedAtEnd := true }
        else bindAll file scope stopAtEnd fuel rest b.dicts (bound :: acc)

/-- Parse and bind a source unit in a fresh file scope, stopping at the first
error or at a top-level `end`. Nothing is evaluated, so nothing changes
`dictionaryPath` or adds synonyms along the way. -/
def bindUnit (dicts : DictState) (file : String) (r : Reader) (stopAtEnd : Bool := true) :
    BoundUnit :=
  let (scope, dicts) := dicts.newFileDictionary
  bindAll file scope stopAtEnd (r.state.tokens.length + 1) r dicts []

def bindSource (source : String) (dicts : DictState := .boot) (synonyms : Synonyms := []) :
    BoundUnit :=
  bindUnit dicts "string" ((Reader.ofString source).withSynonyms synonyms)

end M2Core
