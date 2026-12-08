import Lean.Elab.Command
import M2Core

/-!
# M2Core front end: stage programs and table checks

Each `programs/m1/*.m2` is parsed and compared with its `.expected` file, which
lists one parenthesized tree per statement (`;` marks a statement ended by one)
and then the error, if there is one. To accept new output, run
`lake exe m2core-parse --tree FILE.m2 > FILE.expected` and review the diff.

Two checks against a real Macaulay2 keep the expected files honest:

    python3 scripts/m2core/diff_grouping.py --sets programs      -- grouping
    lake exe m2core-parse --json r.json MacauleanTest/M2Core/programs/m1/*.m2
    python3 scripts/m2core/check_parse_errors.py r.json .        -- error positions

Grouping is not compared where M2 1.25.11 differs from the 1.26.06 source
(`except`, `trap`, `finish`, `~`, `·=`) or where its binder rejects the
statement.
-/

namespace MacauleanTest.M2CoreParse
open _root_.M2Core Lean Elab Command

/-- `check_programs "dir"`: parse every program of `dir`, relative to the folder
of this file, and report every difference. -/
elab "check_programs " dir:str : command => do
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
    let actual := (parseUnit ((Reader.ofBytes bytes).withSynonyms coreSynonyms)).render
    if actual != expected then
      logError m!"{program}\n--- expected\n{expected}\n--- got\n{actual}"
  logInfo m!"checked {programs.size} programs"

/-- info: checked 23 programs -/
#guard_msgs in
check_programs "programs/m1"

/-! ## The precedence table

Rows of §2.3 of the language specification: `(word, lbp, rbp, ubp)`, with 0 where
the specification has no value. -/

private def row (name : String) : Nat × Nat × Nat :=
  let i := wordInfo name
  (i.lbp, i.rbp, i.ubp)

#guard row eofName == (2, 2, 0)
#guard row ")" == (6, 0, 0)
#guard row ";" == (8, 7, 0)
#guard row newlineName == (8, 8, 0)
#guard row "," == (10, 10, 10)
#guard row "then" == (12, 0, 12)
#guard row "=" == (14, 13, 0)
#guard row "->" == (14, 13, 0)
#guard row "+=" == (14, 13, 0)
#guard row "from" == (16, 0, 16)
#guard row "<<" == (18, 18, 18)
#guard row "or" == (28, 27, 0)
#guard row "not" == (34, 0, 34)
#guard row "==" == (36, 35, 0)
#guard row "~" == (36, 35, 36)
#guard row ":" == (40, 39, 0)
#guard row "-" == (50, 50, 50)
#guard row "·" == (52, 52, 0)
#guard row "[" == (56, 0, 6)
#guard row "*" == (58, 58, 58)
#guard row "@" == (60, 59, 0)
#guard row "(" == (62, 0, 6)
#guard row "SPACE" == (62, 61, 0)
#guard row "time" == (62, 0, 12)
#guard row "new" == (62, 0, 16)
#guard row "symbol" == (62, 0, 74)
#guard row "(*)" == (64, 0, 0)
#guard row "@@" == (66, 66, 0)
#guard row "_*" == (68, 0, 0)
#guard row "^" == (70, 70, 0)
#guard row "#" == (70, 70, 61)
#guard row "!" == (72, 0, 0)
#guard augmentedAssignmentOperators.length == 34
#guard augmentedAssignmentOperators.all fun op => row op == (14, 13, 0)

/-! ## Positions -/

private def errorOf (source : String) : String :=
  match (parseSource source).error with
  | some e => toString e
  | none => "ok"

#guard errorOf "x = 1 )" == "1:6: syntax error: unmatched )"
-- columns count bytes from 0, and a tab goes to the next multiple of 8
#guard errorOf "  \t) " == "1:8: syntax error at ')'"
#guard errorOf "é )" == "1:3: syntax error: unmatched )"

/-! ## The front end runs in the kernel -/

example : (parseSource "-2^2").render = "(- (^ 2 2))\n" := by decide +kernel

example : (parseSource "f = x -> (y := x; y + 1);\nif true then 2 else \"s\"").render
    = "(= f (-> x (paren (; (:= y x) (+ y 1))))) ;\n(if true 2 \"s\")\n" := by
  decide +kernel

/-! ## Large inputs do not run out of fuel -/

/-- The number of statements, and whether there was an error. -/
private def statementsOf (source : String) : Nat × Bool :=
  let r := parseSource source
  (r.statements.length, r.error.isSome)

private def long (n : Nat) (head item tail : String) : String :=
  head ++ String.join (List.replicate n item) ++ tail

#guard statementsOf (long 20000 "{0" ", 0" "}") == (1, false)
#guard statementsOf (long 20000 "x" " + x" "") == (1, false)
#guard statementsOf (long 5000 "(x" "; x" ")") == (1, false)
#guard statementsOf (long 5000 "" "- " "x") == (1, false)
#guard statementsOf (long 20000 "" "x\n" "") == (20000, false)

end MacauleanTest.M2CoreParse
