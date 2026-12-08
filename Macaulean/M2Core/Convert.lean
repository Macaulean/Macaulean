import M2Core.Code
import M2Core.Dictionary
import M2Core.Words

/-!
# Conversion of bound trees to `Code` (`d/convertr.d`)

This runs after the *whole* statement has been bound, as in `readeval4`: nesting
depths depend on the final sizes of the scopes.

`d/` walks the left-nested comma and semicolon chains with `makeCodeSequence`.
Here one structural recursion computes, for every tree, its code together with
what it contributes to a surrounding comma or semicolon chain.
-/

namespace M2Core

structure ConvertContext where
  dicts : DictState
  file : String

/-- What `convert` knows about a tree. The code is delayed, so that the inner
nodes of a long comma or semicolon chain do not each build a sequence. -/
structure Converted where
  /-- `treePosition(e)`, built from the children's spans -/
  span : Span
  /-- `convert(e)` -/
  code : Unit → Code
  /-- `fillCodeSequence` with `,`: put the elements before a list -/
  commas : List Code → List Code
  /-- the same with `;` -/
  semis : List Code → List Code

private def leaf (span : Span) (code : Code) : Converted :=
  ⟨span, fun _ => code, (code :: ·), (code :: ·)⟩

private def commaChain (span : Span) (commas : List Code → List Code) : Converted :=
  let code : Unit → Code := fun _ => .sequence (commas []) span
  ⟨span, code, commas, fun acc => code () :: acc⟩

private def semiChain (span : Span) (semis : List Code → List Code) : Converted :=
  let code : Unit → Code := fun _ => .semi (semis []) span
  ⟨span, code, fun acc => code () :: acc, semis⟩

/-- `nestingDepth`: the number of frames between the dictionary a lookup started
in and the one holding the symbol. Scopes without a frame are not counted. -/
private def nestingDepth (s : DictState) (frameID : Nat) : Nat → DictId → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, d, n =>
    let dict := s.dict d
    if dict.frameID == frameID then some n
    else
      match dict.outer with
      | some o => nestingDepth s frameID fuel o
          (if !dict.transient || dict.framesize != 0 then n + 1 else n)
      | none => none

private def internal (pos : Span) (what : String) : Code :=
  .error s!"internal error during conversion: {what}" pos

private def depthOf (ctx : ConvertContext) (sym : SymRef) (dict : DictId) : Option Nat :=
  nestingDepth ctx.dicts sym.frameID (ctx.dicts.nextDict + 1) dict 0

private def tokenSym (t : Token) : Option (SymRef × DictId) :=
  t.ann.bind fun a => a.sym.map fun s => (s, a.dict)

/-- `convertTokenReference` -/
private def tokenReference (ctx : ConvertContext) (t : Token) : Code :=
  let pos := t.span
  match t.kind with
  | .int => .integer (parseInteger (bytesOfText t.text)) pos
  | .string => .string (parseStringLit (bytesOfText t.text)) pos
  | .real =>
    match parseRealLit (bytesOfText t.text) with
    | some r => .realLit r pos
    | none => .error "expected precision to be a small non-negative integer" pos
  | .word =>
    match tokenSym t with
    | none => internal pos s!"unbound token {t.text}"
    | some (sym, dict) =>
      if sym.frameID == 0 then
        if sym.thread then .threadRef sym pos else .globalRef sym pos
      else
        match depthOf ctx sym dict with
        | some n => .localRef n sym.index pos
        | none => internal pos s!"frame of {t.text} not found"

/-- `convertTokenAssignment` -/
private def tokenAssignment (ctx : ConvertContext) (t : Token) (rhs : Code) (rhsSpan : Span) :
    Code :=
  let pos : Span := ⟨t.pos, rhsSpan.stop, rhsSpan.focus⟩
  match tokenSym t with
  | none => internal pos s!"unbound token {t.text}"
  | some (sym, dict) =>
    if sym.frameID == 0 then .globalAssign sym rhs pos
    else
      match depthOf ctx sym dict with
      | some n => .localAssign n sym.index rhs pos
      | none => internal pos s!"frame of {t.text} not found"

/-- `convertGlobalOperator` -/
private def operatorSymbol (t : Token) : Code :=
  match tokenSym t with
  | some (sym, _) => .globalSymbol sym t.span
  | none => internal t.span s!"unbound operator {t.text}"

private def withOper (t : Token) (pos : Span) (k : SymRef → Code) : Code :=
  match tokenSym t with
  | some (sym, _) => k sym
  | none => internal pos s!"unbound operator {t.text}"

private def isOper (t : Token) (name : String) : Bool :=
  match tokenSym t with
  | some (sym, _) => sym.frameID == 0 && sym.name == name
  | none => false

/-- The symbol a `symbol`, `global`, … quotation makes. -/
private inductive QuoteKind where
  | symbol | global | thread | local_

private def quoted (ctx : ConvertContext) (kind : QuoteKind) (t : Token) (pos : Span) : Code :=
  match tokenSym t with
  | none => internal pos s!"unbound token {t.text}"
  | some (sym, dict) =>
    let localClosure :=
      match depthOf ctx sym dict with
      | some n => Code.localSymbol n sym pos
      | none => internal pos s!"frame of {t.text} not found"
    match kind with
    | .symbol =>
      if sym.frameID == 0 then
        if sym.thread then .threadSymbol sym pos else .globalSymbol sym pos
      else localClosure
    | .global => .globalSymbol sym pos
    | .thread => .threadSymbol sym pos
    -- `local x` in a global dictionary: `nestingDepth` gives -1 there
    | .local_ => if sym.frameID == 0 then .localSymbol 0 sym pos else localClosure

/-- The dictionary of the scope opened at keyword `k`: its frame ID and size. -/
private def scopeOf (ctx : ConvertContext) (k : Token) : Nat × Nat :=
  match k.ann.bind (·.newDict) with
  | some d =>
    let dict := ctx.dicts.dict d
    (dict.frameID, dict.framesize)
  | none => (0, 0)

private def brackets (left : Token) (items : List Code) (pos : Span) : Code :=
  if left.text == "(" then
    -- `unseq`: a parenthesized single expression is just that expression
    match items with
    | [x] => x
    | _ => .sequence items pos
  else if left.text == "{" then .list items pos
  else if left.text == "[" then .array items pos
  else .angleBarList items pos

/-- The number of formal parameters of a bound parameter list. -/
private def countParms : ParseTree → Nat
  | .binary lhs _ _ => countParms lhs + 1
  | _ => 1

private def functionParms : ParseTree → Nat × Bool
  | .token _ => (1, true)
  | .parentheses _ c _ => (countParms c, false)
  | _ => (0, false)

/-- The `NewMethod` symbol, under which `new T := f` installs. -/
private def newMethodCode (ctx : ConvertContext) (newClass rhs : Code) (pos : Span) : Code :=
  match ctx.dicts.lookupHere (nameKey "NewMethod") rootDictId with
  | some info => .binary info.ref newClass rhs pos
  | none => internal pos "NewMethod not found"

mutual

def convertTree (ctx : ConvertContext) : ParseTree → Converted
  | .token t => leaf t.span (tokenReference ctx t)
  | .emptyParentheses l r =>
    let pos := Span.left l.span r.span
    leaf pos (if l.text == "(" then .sequence [] pos else brackets l [] pos)
  | .parentheses l c r =>
    let pos := Span.left l.span r.span
    leaf pos (brackets l ((convertTree ctx c).commas []) pos)
  | .adjacent a b =>
    let a := convertTree ctx a
    let b := convertTree ctx b
    let pos := Span.middle a.span b.span
    leaf pos (.adjacent (a.code ()) (b.code ()) pos)
  | .arrow lhs op rhs =>
    let l := (convertTree ctx lhs).span
    let r := convertTree ctx rhs
    let pos := Span.left l r.span
    let (frameID, framesize) := scopeOf ctx op
    let (numparms, restargs) := functionParms lhs
    leaf pos (.function (r.code ()) ⟨frameID, framesize, numparms, restargs⟩ ctx.file pos)
  | .binary lhs op rhs =>
    let l := convertTree ctx lhs
    let r := convertTree ctx rhs
    let pos := Span.center l.span op r.span
    if op.is "," then commaChain pos fun acc => l.commas (r.commas acc)
    else if op.is ";" then semiChain pos fun acc => l.semis (r.semis acc)
    else leaf pos <|
      if isOper op "." || isOper op ".?" then
        match rhs with
        | .token t => withOper op pos fun s => .binary s (l.code ()) (operatorSymbol t) pos
        | _ => internal pos "'.' without a symbol"
      else if op.is "=" || op.is ":=" then
        convertAssignment ctx (op.is ":=") lhs (r.code ()) r.span pos
      else if augmentedAssignmentOperators.contains op.text then
        withOper op pos fun s => .augmentedAssign s (l.code ()) (r.code ()) pos
      else
        withOper op pos fun s => .binary s (l.code ()) (r.code ()) pos
  | .unary op rhs =>
    let r := convertTree ctx rhs
    let pos := Span.left op.span r.span
    if op.is "," then commaChain pos fun acc => Code.null :: r.commas acc
    else if op.is ";" then semiChain pos fun acc => Code.null :: r.semis acc
    else leaf pos (withOper op pos fun s => .unary s (r.code ()) pos)
  | .postfix lhs op =>
    let l := convertTree ctx lhs
    let pos := Span.right l.span op
    leaf pos (withOper op pos fun s => .unary s (l.code ()) pos)
  | .quote k r =>
    let pos := Span.left k.span r.span
    leaf pos (quoted ctx .symbol r pos)
  | .globalQuote k r =>
    let pos := Span.left k.span r.span
    leaf pos (quoted ctx .global r pos)
  | .threadQuote k r =>
    let pos := Span.left k.span r.span
    leaf pos (quoted ctx .thread r pos)
  | .localQuote k r =>
    let pos := Span.left k.span r.span
    leaf pos (quoted ctx .local_ r pos)
  | .ifThen k p t =>
    let p := convertTree ctx p
    let t := convertTree ctx t
    let pos := Span.left k.span t.span
    leaf pos (.ifThen (p.code ()) (t.code ()) .null pos)
  | .ifThenElse k p t f =>
    let p := convertTree ctx p
    let t := convertTree ctx t
    let f := convertTree ctx f
    let pos := Span.left k.span f.span
    leaf pos (.ifThen (p.code ()) (t.code ()) (f.code ()) pos)
  | .try_ k p =>
    let p := convertTree ctx p
    let pos := Span.left k.span p.span
    leaf pos (.tryCode (p.code ()) .null .null .null 0 0 pos)
  | .tryThen k p s =>
    let p := convertTree ctx p
    let s := convertTree ctx s
    let pos := Span.left k.span s.span
    leaf pos (.tryCode (p.code ()) (s.code ()) .null .null 0 0 pos)
  | .tryThenElse k p s a =>
    let p := convertTree ctx p
    let s := convertTree ctx s
    let a := convertTree ctx a
    let pos := Span.left k.span a.span
    leaf pos (.tryCode (p.code ()) (s.code ()) (a.code ()) .null 0 0 pos)
  | .tryElse k p a =>
    let p := convertTree ctx p
    let a := convertTree ctx a
    let pos := Span.left k.span a.span
    leaf pos (.tryCode (p.code ()) .null (a.code ()) .null 0 0 pos)
  | .tryDo k p _ b =>
    let p := convertTree ctx p
    let b := convertTree ctx b
    let pos := Span.left k.span b.span
    let (frameID, framesize) := scopeOf ctx k
    leaf pos (.tryCode (p.code ()) .null .null (b.code ()) frameID framesize pos)
  | .tryThenDo k p s _ b =>
    let p := convertTree ctx p
    let s := convertTree ctx s
    let b := convertTree ctx b
    let pos := Span.left k.span b.span
    let (frameID, framesize) := scopeOf ctx k
    leaf pos (.tryCode (p.code ()) (s.code ()) .null (b.code ()) frameID framesize pos)
  | .catch_ k p =>
    let p := convertTree ctx p
    let pos := Span.left k.span p.span
    leaf pos (.catchCode (p.code ()) pos)
  | .whileDo k p b =>
    let p := convertTree ctx p
    let b := convertTree ctx b
    let pos := Span.left k.span b.span
    leaf pos (.whileDo (p.code ()) (b.code ()) pos)
  | .whileList k p l =>
    let p := convertTree ctx p
    let l := convertTree ctx l
    let pos := Span.left k.span l.span
    leaf pos (.whileList (p.code ()) (l.code ()) pos)
  | .whileListDo k p l b =>
    let p := convertTree ctx p
    let l := convertTree ctx l
    let b := convertTree ctx b
    let pos := Span.left k.span b.span
    leaf pos (.whileListDo (p.code ()) (l.code ()) (b.code ()) pos)
  | .for_ k v inC fromC toC whenC listC doC =>
    let v := (convertTree ctx v).span
    let inC := convertOption ctx inC
    let fromC := convertOption ctx fromC
    let toC := convertOption ctx toC
    let whenC := convertOption ctx whenC
    let listC := convertOption ctx listC
    let doC := convertOption ctx doC
    let last := match doC.2, listC.2 with
      | some d, _ => d
      | none, some l => l
      | none, none => v
    let pos := Span.left k.span last
    let (frameID, framesize) := scopeOf ctx k
    leaf pos (.forLoop inC.1 fromC.1 toC.1 whenC.1 listC.1 doC.1 frameID framesize pos)
  | .new_ k c p i =>
    let c := convertTree ctx c
    let p := convertOption ctx p
    let i := convertOption ctx i
    let last := match i.2, p.2 with
      | some i, _ => i
      | none, some p => p
      | none, none => c.span
    let pos := Span.left k.span last
    leaf pos <|
      match p.2, i.2 with
      | none, none => .new_ (c.code ()) pos
      | none, some _ => .newFrom (c.code ()) i.1 pos
      | some _, none => .newOf (c.code ()) p.1 pos
      | some _, some _ => .newOfFrom (c.code ()) p.1 i.1 pos
  | .dummy p => leaf ⟨p, p, p⟩ .null

/-- The code of an optional clause, and its span if it is present. -/
def convertOption (ctx : ConvertContext) : Option ParseTree → Code × Option Span
  | none => (.null, none)
  | some t =>
    let t := convertTree ctx t
    (t.code (), some t.span)

/-- The `=` and `:=` cases, by the shape of the left side. `rhs` is already
converted. -/
def convertAssignment (ctx : ConvertContext) (colon : Bool) :
    ParseTree → Code → Span → Span → Code
  | .token t, rhs, rhsSpan, _ => tokenAssignment ctx t rhs rhsSpan
  | .parentheses l c _, rhs, rhsSpan, _ =>
    .parallelAssign colon ((convertTree ctx c).commas []) rhs ⟨l.pos, rhsSpan.stop, rhsSpan.focus⟩
  | .emptyParentheses l _, rhs, rhsSpan, _ =>
    .parallelAssign colon [] rhs ⟨l.pos, rhsSpan.stop, rhsSpan.focus⟩
  | .unary o r, rhs, _, pos =>
    .ternary (if colon then .unaryInstallMethod else .unaryInstallValue)
      (operatorSymbol o) ((convertTree ctx r).code ()) rhs pos
  | .postfix l o, rhs, _, pos =>
    .ternary (if colon then .unaryInstallMethod else .unaryInstallValue)
      (operatorSymbol o) ((convertTree ctx l).code ()) rhs pos
  | .binary a o b, rhs, _, pos =>
    let a := ((convertTree ctx a).code ())
    if colon then
      .multary .installMethod [operatorSymbol o, a, ((convertTree ctx b).code ()), rhs] pos
    else if isOper o "#" then .ternary .assignElem a ((convertTree ctx b).code ()) rhs pos
    else if isOper o "." then
      match b with
      | .token t => .ternary .assignElem a (operatorSymbol t) rhs pos
      | _ => internal pos "'.' without a symbol"
    else .multary .installValue [operatorSymbol o, a, ((convertTree ctx b).code ()), rhs] pos
  | .adjacent a b, rhs, _, pos =>
    match ctx.dicts.lookupHere (nameKey "SPACE") rootDictId with
    | some space =>
      .multary (if colon then .installMethod else .installValue)
        [.globalSymbol space.ref pos, ((convertTree ctx a).code ()), ((convertTree ctx b).code ()), rhs] pos
    | none => internal pos "SPACE not found"
  | .new_ _ c p i, rhs, _, pos =>
    let c := ((convertTree ctx c).code ())
    if !colon then internal pos "assignment to new"
    else
      match p, i with
      | none, none => newMethodCode ctx c rhs pos
      | none, some i => .ternary .assignNewFrom c ((convertTree ctx i).code ()) rhs pos
      | some p, none => .ternary .assignNewOf c ((convertTree ctx p).code ()) rhs pos
      | some p, some i =>
        .multary .assignNewOfFrom [c, ((convertTree ctx p).code ()), ((convertTree ctx i).code ()), rhs] pos
  | _, _, _, pos => internal pos "left hand side of assignment"

end

/-- `convert` -/
def convert (ctx : ConvertContext) (e : ParseTree) : Code := (convertTree ctx e).code ()

end M2Core
