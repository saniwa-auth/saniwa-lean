import Saniwa.Grammar
import Saniwa.Vocabulary.Grammar
import Saniwa.Grammar.Sources
import Saniwa.External.Grammar
open Lean Elab Command

namespace Saniwa

partial def leaves (stx : Syntax) : Array Syntax :=
  match stx with
  | .atom .. | .ident .. => #[stx]
  | .node _ _ args => args.foldl (fun acc a => acc ++ leaves a) #[]
  | .missing => #[]

def lineColumn (stx : Syntax) : CommandElabM (Option Nat) := do
  let some pos := stx.getPos? | return none
  let map ← getFileMap
  let p := map.toPosition pos
  let before := String.Pos.Raw.extract map.source (map.ofPosition ⟨p.line, 0⟩) pos
  return if before.all (· == ' ') then some p.column else none

def startsAt (stx : Syntax) (column : Nat) (required : Bool := true) : CommandElabM Unit := do
  let some head := (leaves stx)[0]? | return
  match ← lineColumn head with
  | some c =>
    unless c == column do
      logErrorAt head s!"bad indentation: indent this line by {column} spaces (it has {c})"
  | none =>
    if required then logErrorAt head s!"bad indentation: start a new line here and indent it by {column} spaces"

def deeperThan (stx : Syntax) (base : Nat) : CommandElabM Unit := do
  for leaf in (leaves stx).toList.drop 1 do
    if let some c ← lineColumn leaf then
      unless c > base do
        logErrorAt leaf s!"bad indentation: indent a continuation line by at least {base + 1} spaces (it has {c})"

partial def alignFields (stx : Syntax) : CommandElabM Unit := do
  if let .node _ _ args := stx then
    if args.size == 4 && args[1]!.isAtom && args[1]!.getAtomVal.trimAscii == "{" then
      let mut first : Option Nat := none
      for f in args[2]!.getArgs do
        if let some c ← lineColumn f[0] then
          match first with
          | none => first := some c
          | some w =>
            unless c == w do
              logErrorAt f[0] s!"bad indentation: indent the fields of one record by the same number of spaces ({w}; this one has {c})"
    args.forM alignFields

def block (stx : Syntax) (column : Nat) (required : Bool := true) : CommandElabM Unit := do
  startsAt stx column required
  deeperThan stx column

partial def stmtBlock (stmts : Array Syntax) (column : Nat) (sameLine : Bool := false) :
    CommandElabM Unit := do
  for h : i in [0:stmts.size] do
    let st := stmts[i]
    block st column (required := !(sameLine && i == 0))
    if st.getKind == ``stmtMatch then
      for arm in st[2].getArgs do
        block arm (column + 2)
        stmtBlock arm[2].getArgs (column + 4) (sameLine := true)
    if st.getKind == ``stmtRun then
      if let some also := st[5].getOptional? then
        stmtBlock also[5].getArgs (column + 2) (sameLine := true)

def headerBelow (stx : Syntax) : CommandElabM Unit := do
  for leaf in (leaves stx).toList.drop 1 do
    if (← lineColumn leaf) == some 0 then
      logErrorAt leaf "bad indentation: indent the continuation lines of a header"

def checkRuleLayout (d : Syntax) : CommandElabM Unit := do
  startsAt d 0
  headerBelow (mkNullNode (d.getArgs.extract 0 7))
  if !d[7].isNone then startsAt d[7] 2
  let body := d[8]
  if body.getKind == ``bodySteps then
    for st in body[0].getArgs do
      startsAt st 2
      deeperThan (mkNullNode #[st[0], st[1], st[3], st[4], st[5]]) 2
      if !st[2].isNone then startsAt st[2] 4 (required := false)
    block (mkNullNode #[body[1], body[2]]) 2
  else if body.getKind == ``bodyMatch then
    block (mkNullNode #[body[0], body[1]]) 2
    for arm in body[2].getArgs do block arm 4
  else block body 2
  alignFields body

def checkSourceLayout (d : Syntax) : CommandElabM Unit := do
  headerBelow (mkNullNode (d.getArgs.extract 0 2))
  block d[2] 2 (required := false)
  let fields := d.getArgs.extract 3 d.getNumArgs
  if d.getKind == ``saniwaRequirement then
    for field in [#[0, 1], #[2, 3], #[4], #[5, 6], #[7, 8], #[9, 10], #[11, 12]] do
      block (mkNullNode (field.map (fields[·]!))) 2
  else if d.getKind == ``saniwaDocument then
    for field in [#[0, 1], #[2, 3], #[4, 5], #[6, 7], #[8, 9]] do
      block (mkNullNode (field.map (fields[·]!))) 2
  else if d.getKind == ``saniwaDesignDecision then
    block (mkNullNode (fields.extract 0 2)) 2
    block fields[2]! 2

def checkDeclLayout (d : Syntax) : CommandElabM Unit := do
  startsAt d 0
  let k := d.getKind
  if k == ``saniwaRule then checkRuleLayout d
  else if isSourceKind k then checkSourceLayout d
  else if k == ``saniwaExternal then
    headerBelow (mkNullNode (d.getArgs.extract 0 7))
    if !d[7].isNone then startsAt d[7] 2
  else if k == ``saniwaBasisDecl then
    startsAt d[2] 2 (required := false)
    for item in d[3].getArgs do block item 2
  else if [``saniwaEvent, ``saniwaHistory, ``saniwaGroup].contains k then
    headerBelow d
  else if k == ``saniwaOn then
    stmtBlock d[5].getArgs 2
    if !d[6].isNone then block d[6] 2
  else if k == ``saniwaClaim then
    for (kw, e) in [(d[2], d[3]), (d[4], d[5]), (d[6], d[7])] do block (mkNullNode #[kw, e]) 2
  else if k == ``saniwaTransition then
    headerBelow (mkNullNode #[d[0], d[1], d[2]])
    stmtBlock d[3].getArgs 2
    alignFields d[3]
  else if k == ``saniwaInvariant then
    headerBelow (mkNullNode #[d[0], d[1], d[2]])
    block d[3] 2
  else if k == ``saniwaAction || k == ``saniwaAttack then
    let at_ := if k == ``saniwaAttack then 1 else 0
    if !d[2 + at_].isNone then startsAt d[2 + at_] 2
    for b in d[3 + at_].getArgs do block b 2
    stmtBlock d[4 + at_].getArgs 2
    if k == ``saniwaAction && !d[5].isNone then block d[5] 2
    alignFields d
  else if [``saniwaIdentifier, ``saniwaDuration].contains k then
    headerBelow d
  else if [``saniwaText, ``saniwaEnum, ``saniwaUnion, ``saniwaRecord].contains k then
    headerBelow (mkNullNode #[d[0], d[1], d[2]])
    for line in d[3].getArgs do block line 2
  else if valueDeclKinds.contains k then
    headerBelow (mkNullNode #[d[0], d[1], d[2], d[3], d[4]])
    block d[5] 2
    alignFields d[5]
  else if k == ``saniwaState then
    for line in d[1].getArgs do
      block line 2
      alignFields line
  else logErrorAt d "internal error: this declaration has no layout rule"

end Saniwa
