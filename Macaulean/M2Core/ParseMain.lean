import Lean.Data.Json
import M2Core

/-!
# `m2core-parse`

Parse and bind Macaulay2 files or whole corpora and report, per
`docs/m2core/harness.md`. Every file is bound against a fresh boot dictionary in
its own file scope; nothing is evaluated.
-/

open Lean (Json)
open M2Core

namespace M2Core.ParseTool

structure FileResult where
  path : String
  lines : Nat
  /-- statements parsed and bound -/
  statementsOk : Nat
  stoppedAtEnd : Bool
  /-- the first error; `cls` tells a parse error from a bind error -/
  error : Option ParseError
  errorStatement : Option Pos

def FileResult.ok (r : FileResult) : Bool := r.error.isNone

def FileResult.bindFailed (r : FileResult) : Bool := r.error.any (·.cls == .bind)

/-- How the files of a corpus are read: the synonyms of the parser and the
dictionaries of the binder. -/
structure Setup where
  synonyms : Synonyms
  dicts : DictState
  parseOnly : Bool := false

def Setup.make (preCore parseOnly : Bool) : Setup :=
  if preCore then { synonyms := [], dicts := .boot, parseOnly }
  else { synonyms := coreSynonyms, dicts := .bootWithCoreSynonyms, parseOnly }

def parseFile (setup : Setup) (stopAtEnd : Bool) (root : System.FilePath) (path : String) :
    IO FileResult := do
  let bytes ← IO.FS.readBinFile (root / path)
  let list := bytes.data.toList
  let lines := list.foldl (fun n b => if b == '\n'.toUInt8 then n + 1 else n) 0
  let reader := (Reader.ofBytes list).withSynonyms setup.synonyms
  if setup.parseOnly then
    let result := parseUnit reader stopAtEnd
    return { path, lines, statementsOk := result.statements.length
             stoppedAtEnd := result.stoppedAtEnd, error := result.error
             errorStatement := result.errorStatement }
  else
    let result := bindUnit setup.dicts path reader stopAtEnd
    return { path, lines, statementsOk := result.statements.length
             stoppedAtEnd := result.stoppedAtEnd, error := result.error
             errorStatement := result.errorStatement }

/-! ## Corpora (`harness.md` §2) -/

def corpusNames : List String := ["P-core", "P-pkg", "P-tests"]

private def walk (root : System.FilePath) (dir : String) : IO (Array String) := do
  let base := (root / dir).toString
  let paths ← (root / dir).walkDir
  return paths.filterMap fun p =>
    let p := p.toString
    if p.endsWith ".m2" then some (dir ++ (p.drop base.length).toString) else none

private def dirFiles (root : System.FilePath) (dir : String) : IO (Array String) := do
  let entries ← (root / dir).readDir
  return entries.filterMap fun e =>
    if e.fileName.endsWith ".m2" then some (dir ++ "/" ++ e.fileName) else none

/-- The files of a corpus, relative to the Macaulay2 source folder, sorted. -/
def corpusFiles (root : System.FilePath) (corpus : String) : IO (Array String) := do
  let files ← match corpus with
    | "P-core" => pure ((← dirFiles root "m2").push "m2/startup.m2.in")
    | "P-pkg" => walk root "packages"
    | "P-tests" => pure ((← dirFiles root "tests/normal") ++ (← dirFiles root "tests/engine"))
    | _ => throw <| IO.userError s!"unknown corpus {corpus}"
  return files.qsort (· < ·)

/-- The files of `P-core` are read while Core is loading, before `exports.m2`
makes the synonyms; everything else is read afterwards. -/
def corpusPreCore (corpus : String) : Bool := corpus == "P-core"

/-! ## Reports (`harness.md` §4, §5) -/

structure Report where
  scenario : String
  files : Array FileResult
  milliseconds : Nat

namespace Report

def filesOk (r : Report) : Nat := (r.files.filter (·.ok)).size
def statementsOk (r : Report) : Nat := r.files.foldl (fun n f => n + f.statementsOk) 0
def lines (r : Report) : Nat := r.files.foldl (fun n f => n + f.lines) 0

private def errorJson (e : ParseError) (statement : Option Pos) : Json :=
  Json.mkObj <|
    [("line", (e.pos.line : Json)), ("col", (e.pos.col : Json)), ("class", (e.cls.name : Json)),
     ("message", (e.message : Json))]
    ++ (match statement with
        | some p => [("statement_line", (p.line : Json)), ("statement_col", (p.col : Json))]
        | none => [])

private def fileJson (f : FileResult) : Json :=
  Json.mkObj <|
    [("path", (f.path : Json)), ("ok", (f.ok : Json)), ("statements_ok", (f.statementsOk : Json))]
    ++ (if f.stoppedAtEnd then [("stopped_at_end", (true : Json))] else [])
    ++ (match f.error with
        | some e => [("first_error", errorJson e f.errorStatement)]
        | none => [])

private def summaryJson (r : Report) : List (String × Json) :=
  [("files_total", (r.files.size : Json)), ("files_ok", (r.filesOk : Json)),
   ("statements_ok", (r.statementsOk : Json))]

def bindFailures (r : Report) : Nat := (r.files.filter (·.bindFailed)).size

def toJson (r : Report) (m2coreCommit m2Commit : String) : Json :=
  Json.mkObj
    [("m2core_commit", (m2coreCommit : Json)), ("m2_source_commit", (m2Commit : Json)),
     ("scenario", (r.scenario : Json)),
     ("summary", Json.mkObj (summaryJson r ++
        [("lines", (r.lines : Json)), ("milliseconds", (r.milliseconds : Json)),
         ("files_with_parse_error", ((r.files.size - r.filesOk - r.bindFailures : Nat) : Json)),
         ("files_with_bind_error", (r.bindFailures : Json))])),
     ("files", Json.arr (r.files.map fileJson))]

/-- The committed form: summary and per-file counts, one file per line. -/
def baselineText (r : Report) (m2Commit : String) : String :=
  let files := r.files.toList.map fun f =>
    "    " ++ (Json.mkObj [("path", (f.path : Json)), ("ok", (f.ok : Json)),
      ("statements_ok", (f.statementsOk : Json))]).compress
  "{\n  \"scenario\": " ++ (r.scenario : Json).compress
    ++ ",\n  \"m2_source_commit\": " ++ (m2Commit : Json).compress
    ++ ",\n  \"summary\": " ++ (Json.mkObj (summaryJson r)).compress
    ++ ",\n  \"files\": [\n" ++ ",\n".intercalate files ++ "\n  ]\n}\n"

end Report

/-- The regressions of a report against a baseline (`harness.md` §5), and the
number of files that improved. -/
def compareBaseline (r : Report) (baseline : Json) : Except String (List String × Nat) := do
  let files ← (← baseline.getObjVal? "files").getArr?
  let mut current : Std.HashMap String FileResult := {}
  for f in r.files do current := current.insert f.path f
  let mut regressions : List String := []
  let mut improved := 0
  for entry in files do
    let path ← (← entry.getObjVal? "path").getStr?
    let ok ← (← entry.getObjVal? "ok").getBool?
    let count ← (← entry.getObjVal? "statements_ok").getNat?
    match current[path]? with
    | none => regressions := s!"{path}: in the baseline but not found" :: regressions
    | some f =>
      if ok && !f.ok then
        regressions := s!"{path}: no longer parses and binds" :: regressions
      else if f.statementsOk < count then
        regressions := s!"{path}: statements_ok {count} -> {f.statementsOk}" :: regressions
      else if (f.ok && !ok) || f.statementsOk > count then
        improved := improved + 1
  return (regressions.reverse, improved)

/-! ## Command line -/

structure Options where
  m2Src : Option String := none
  corpora : List String := []
  files : List String := []
  json : Option String := none
  baseline : Option String := none
  writeBaseline : Option String := none
  tree : Bool := false
  exprs : List String := []
  batch : Option String := none
  quiet : Bool := false
  dump : Option String := none
  preCore : Bool := false
  pastEnd : Bool := false
  code : Bool := false
  parseOnly : Bool := false

def usage : String :=
"usage: m2core-parse [options] [file ...]
  --corpus P-core|P-pkg|P-tests|all   parse and bind a corpus (repeatable)
  --m2-src DIR          Macaulay2 source folder (or M2CORE_M2_SRC;
                        default ../M2/M2/Macaulay2 next to the repository)
  --json OUT            write the report as JSON
  --baseline PATH       fail on regressions; PATH is a file, or a directory
                        holding <corpus>.json
  --write-baseline DIR  write <corpus>.json baselines into DIR
  --quiet               do not list failing files
  --past-end            keep parsing after a top-level `end` (for inspecting the
                        parser; M2 does not read that text, so no baselines)
  --pre-core            single files and expressions: read without the synonyms
                        that Core exports (corpora decide this themselves)
  --parse-only          do not bind (no baselines)
  --tree                print the parse trees of the given files
  --code                print the bound code and frames, of the given files or
                        of --expr and --batch sources
  --expr SOURCE         print the parse trees (with --code, the code) of SOURCE
  --batch FILE          FILE holds NUL-separated sources; print each one's trees
                        (or code), followed by a line holding only %%; with
                        --code, global symbols carry over between sources
  --dump OUT            one JSON line per statement of the files and corpora,
                        with its file, source range and tree"

private def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--m2-src" :: v :: r, o => parseArgs r { o with m2Src := some v }
  | "--corpus" :: v :: r, o =>
    let new := if v == "all" then corpusNames else [v]
    parseArgs r { o with corpora := o.corpora ++ new }
  | "--json" :: v :: r, o => parseArgs r { o with json := some v }
  | "--baseline" :: v :: r, o => parseArgs r { o with baseline := some v }
  | "--write-baseline" :: v :: r, o => parseArgs r { o with writeBaseline := some v }
  | "--tree" :: r, o => parseArgs r { o with tree := true }
  | "--code" :: r, o => parseArgs r { o with code := true }
  | "--parse-only" :: r, o => parseArgs r { o with parseOnly := true }
  | "--expr" :: v :: r, o => parseArgs r { o with exprs := o.exprs ++ [v] }
  | "--batch" :: v :: r, o => parseArgs r { o with batch := some v }
  | "--past-end" :: r, o => parseArgs r { o with pastEnd := true }
  | "--pre-core" :: r, o => parseArgs r { o with preCore := true }
  | "--quiet" :: r, o => parseArgs r { o with quiet := true }
  | "--dump" :: v :: r, o => parseArgs r { o with dump := some v }
  | a :: r, o =>
    if a.startsWith "--" then .error s!"unknown or incomplete option {a}"
    else parseArgs r { o with files := o.files ++ [a] }

/-- The source folder: option, then environment, then next to the repository
(found by walking up from the current directory to `lakefile.toml`). -/
def findM2Src (o : Options) : IO System.FilePath := do
  if let some d := o.m2Src then return d
  if let some d ← IO.getEnv "M2CORE_M2_SRC" then return d
  let mut dir ← IO.currentDir
  for _ in [0:64] do
    if (← (dir / "lakefile.toml").pathExists) then
      return dir / ".." / "M2" / "M2" / "Macaulay2"
    match dir.parent with
    | some p => dir := p
    | none => break
  throw <| IO.userError "cannot locate the repository; use --m2-src"

private def gitCommit (dir : System.FilePath) : IO String := do
  try
    let out ← IO.Process.output
      { cmd := "git", args := #["-C", dir.toString, "rev-parse", "--short=8", "HEAD"] }
    if out.exitCode == 0 then return out.stdout.trimAscii.toString else return "unknown"
  catch _ => return "unknown"

private def describe (f : FileResult) : String :=
  match f.error with
  | some e =>
    s!"{f.path}:{e.pos.line}:{e.pos.col}: {e.message} (after {f.statementsOk} statements)"
  | none => s!"{f.path}: ok, {f.statementsOk} statements"

private def runCorpus (o : Options) (root : System.FilePath) (scenario : String)
    (paths : Array String) : IO Report := do
  let start ← IO.monoMsNow
  let mut files := #[]
  let preCore := if scenario == "files" then o.preCore else corpusPreCore scenario
  let setup := Setup.make preCore o.parseOnly
  for path in paths do
    files := files.push (← parseFile setup (!o.pastEnd) root path)
  let report : Report := { scenario, files, milliseconds := (← IO.monoMsNow) - start }
  unless o.quiet do
    for f in report.files do
      unless f.ok do IO.println (describe f)
  IO.println s!"{scenario}: {report.filesOk}/{report.files.size} files ok \
    ({report.files.size - report.filesOk - report.bindFailures} parse errors, \
    {report.bindFailures} bind errors), {report.statementsOk} statements, {report.lines} lines, \
    {report.milliseconds} ms"
  if report.files.any (fun f => f.error.any (·.cls == .fuel)) then
    throw <| IO.userError "internal error: the front end ran out of fuel"
  return report

private def dumpStatements (out : IO.FS.Stream) (synonyms : Synonyms) (root : System.FilePath)
    (path : String) : IO Unit := do
  let bytes := (← IO.FS.readBinFile (root / path)).data.toList
  let result := parseUnit ((Reader.ofBytes bytes).withSynonyms synonyms)
  for s in result.statements do
    let span := s.tree.span
    out.putStrLn <| (Json.mkObj
      [("file", (path : Json)),
       ("start", Json.arr #[(span.start.line : Json), (span.start.col : Json)]),
       ("stop", Json.arr #[(span.stop.line : Json), (span.stop.col : Json)]),
       ("tree", (s.tree.toSExpr : Json))]).compress

/-- Print token text as the bytes it stands for: string literals are bytes. -/
private def emit (text : String) : IO Unit := do
  (← IO.getStdout).write ⟨(bytesOfText text).toArray⟩

def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => do
      IO.eprintln e
      IO.eprintln usage
      return 2
  let setup := Setup.make o.preCore o.parseOnly
  let synonyms := setup.synonyms
  -- the output for one source, and whether it has an error
  let show_ (name : String) (bytes : List UInt8) : String × Bool :=
    let reader := (Reader.ofBytes bytes).withSynonyms synonyms
    if o.code then
      let r := bindUnit setup.dicts name reader
      (r.render, r.error.isSome)
    else
      let r := parseUnit reader
      (r.render, r.error.isSome)
  if let some file := o.batch then
    let text ← IO.FS.readFile file
    -- like `value` in one M2 session: each source gets its own file scope, and
    -- the globals it creates stay for the later ones
    let mut dicts := setup.dicts
    for source in text.splitOn "\x00" do
      let reader := (Reader.ofString source).withSynonyms synonyms
      if o.code then
        let r := bindUnit dicts "string" reader
        dicts := r.dicts
        emit r.render
      else emit (parseUnit reader).render
      IO.println "%%"
    return 0
  if !o.exprs.isEmpty then
    let mut failed := false
    for e in o.exprs do
      let (text, error) := show_ "string" e.toUTF8.data.toList
      emit text
      failed := failed || error
    return if failed then 1 else 0
  if o.tree || o.code then
    let mut failed := false
    for f in o.files do
      let (text, error) := show_ f (← IO.FS.readBinFile f).data.toList
      emit text
      failed := failed || error
    return if failed then 1 else 0
  if o.corpora.isEmpty && o.files.isEmpty then
    IO.eprintln usage
    return 2
  if (o.pastEnd || o.parseOnly) && (o.baseline.isSome || o.writeBaseline.isSome) then
    IO.eprintln "--past-end and --parse-only cannot be used with baselines"
    return 2
  if let some out := o.dump then
    let handle ← IO.FS.Handle.mk out .write
    let stream := IO.FS.Stream.ofHandle handle
    for f in o.files do
      dumpStatements stream synonyms "." f
    if o.corpora.isEmpty then return 0
    let root ← findM2Src o
    for c in o.corpora do
      for path in (← corpusFiles root c) do
        dumpStatements stream (Setup.make (corpusPreCore c) true).synonyms root path
    return 0
  let mut reports : Array Report := #[]
  let mut m2Commit := "unknown"
  if !o.files.isEmpty then
    reports := reports.push (← runCorpus o "." "files" o.files.toArray)
  if !o.corpora.isEmpty then
    let root ← findM2Src o
    m2Commit ← gitCommit root
    for c in o.corpora do
      reports := reports.push (← runCorpus o root c (← corpusFiles root c))
  if let some out := o.json then
    let commit ← gitCommit "."
    let jsons := reports.map (·.toJson commit m2Commit)
    let json := if jsons.size == 1 then jsons[0]! else Json.arr jsons
    IO.FS.writeFile out (json.pretty ++ "\n")
  let mut status : UInt32 := 0
  if let some path := o.baseline then
    for r in reports do
      let isDir ← System.FilePath.isDir path
      let file : System.FilePath := if isDir then path / s!"{r.scenario}.json" else path
      let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
      let (regressions, improved) ← IO.ofExcept (compareBaseline r baseline)
      for line in regressions do IO.println s!"REGRESSION {line}"
      IO.println s!"{r.scenario} against {file}: {regressions.length} regressions, \
        {improved} improved files"
      unless regressions.isEmpty do status := 1
  if let some dir := o.writeBaseline then
    IO.FS.createDirAll dir
    for r in reports do
      IO.FS.writeFile (System.FilePath.mk dir / s!"{r.scenario}.json") (r.baselineText m2Commit)
  return status

end M2Core.ParseTool

def main (args : List String) : IO UInt32 := M2Core.ParseTool.run args
