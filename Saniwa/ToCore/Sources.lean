import Saniwa.Env
import Saniwa.Grammar.Sources
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

private def normalized (s : String) : String :=
  " ".intercalate ((s.splitToList Char.isWhitespace).filter (!·.isEmpty))

private def textOf (stx : Syntax) (what : String) : CommandElabM String := do
  let s := normalized (stx.isStrLit?.getD "")
  if s.isEmpty then throwErrorAt stx s!"the {what} is empty"
  return s

private partial def matching (p : Syntax → Bool) (stx : Syntax) : List Syntax :=
  if p stx then [stx] else stx.getArgs.toList.flatMap (matching p)

private def singleName (stx : Syntax) : CommandElabM String := do
  if stx.getId.components.length != 1 then throwErrorAt stx "a name cannot contain \".\""
  return nameOf stx

private def daysInMonth (year month : Nat) : Nat :=
  if month == 2 then
    if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
  else if [4, 6, 9, 11].contains month then 30
  else 31

private def isFullDate (date : String) : Bool :=
  let number (digits : List Char) : Option Nat :=
    if digits.all Char.isDigit then (String.ofList digits).toNat? else none
  match date.toList with
  | [y₁, y₂, y₃, y₄, '-', m₁, m₂, '-', d₁, d₂] =>
    match number [y₁, y₂, y₃, y₄], number [m₁, m₂], number [d₁, d₂] with
    | some year, some month, some day =>
      1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysInMonth year month
    | _, _, _ => false
  | _ => false

private def actorSource (d : Syntax) : CommandElabM Core.Actor := do
  let name ← singleName d[1]
  if name == "unspecified" then
    throwErrorAt d[1] "unspecified cannot be used as an actor name"
  if (actorOf (← getEnv) name).isSome then throwErrorAt d[1] s!"duplicate actor: {name}"
  return { name, title := ← textOf d[2] "actor title" }

private def documentSource (d : Syntax) : CommandElabM Core.Document := do
  let id := idText d[1]
  if (documentOf (← getEnv) id).isSome then throwErrorAt d[1] s!"duplicate document ID: {id}"
  let title ← textOf d[2] "document title"
  let version ← textOf d[4] "version"
  let date ← textOf d[6] "date"
  unless isFullDate date do
    throwErrorAt d[6] s!"\"{date}\" is not a date in the form YYYY-MM-DD"
  let url ← textOf d[10] "url"
  let keywords ← match matching (·.isStrLit?.isSome) d[12] with
    | [«section», statement] =>
      pure <| some
        { «section» := ← textOf «section» "keywords section"
          statement := ← textOf statement "keywords statement" }
    | _ => pure none
  return {
    id, title, version, date, url, keywords
    status := if atomText d[8] == "draft" then .draft else .standard }

private def levelOf (stx : Syntax) : CommandElabM Core.Level := do
  let word := " ".intercalate ((matching (· matches .atom ..) stx).map atomText)
  let some level := Core.Level.all.find? (·.word == word)
    | throwErrorAt stx s!"internal error: unknown level {word}"
  return level

private def requirementSource (d : Syntax) : CommandElabM Core.Requirement := do
  let env ← getEnv
  let id := idText d[1]
  let segments := id.splitOn "/"
  if segments.any (·.isEmpty) then
    throwErrorAt d[1] s!"a requirement ID cannot have an empty part: {id}"
  if (requirementOf env id).isSome then throwErrorAt d[1] s!"duplicate requirement ID: {id}"
  let documentId := segments.headD ""
  let some document := documentOf env documentId
    | throwErrorAt d[1]
        s!"unknown document: {documentId}. A requirement ID starts with the ID of its document"
  let title ← textOf d[2] "requirement title"
  let «section» ← textOf d[4] "section"
  let level ← levelOf d[6]
  if level != .none && document.keywords.isNone then
    throwErrorAt d[6]
      s!"document {documentId} declares no keywords, so the level must be none"
  let under ← d[7].getArgs[1]?.mapM fun ref => do
    let parent := idText ref
    if parent == id then throwErrorAt ref s!"the \"under\" chain is circular: {id}"
    let some p := requirementOf env parent
      | throwErrorAt ref s!"unknown requirement ID: {parent}"
    unless p.document == documentId do
      throwErrorAt ref s!"requirement {parent} belongs to another document: {p.document}"
    return parent
  let name ← singleName d[9]
  let subject ← if name == "unspecified" then pure Core.Subject.unspecified else
    if (actorOf env name).isSome then pure (Core.Subject.actor name)
    else throwErrorAt d[9] s!"unknown actor: {name}"
  return {
    id, title, «section», level, under, subject
    document := documentId
    condition := ← textOf d[11] "condition"
    quote := ← textOf d[13] "quote"
    verified := atomText d[15] == "yes" }

private def designDecisionSource (d : Syntax) : CommandElabM Core.DesignDecision := do
  let env ← getEnv
  let id := idText d[1]
  if (designDecisionOf env id).isSome then
    throwErrorAt d[1] s!"duplicate design decision ID: {id}"
  let summary ← textOf d[2] "design decision summary"
  let reason ← textOf d[4] "reason"
  let mut relates : List String := []
  for ref in (d[5].getArgs[1]?.map (·.getArgs)).getD #[] do
    let requirement := idText ref
    unless (requirementOf env requirement).isSome do
      throwErrorAt ref s!"unknown requirement ID: {requirement}"
    if relates.contains requirement then
      throwErrorAt ref s!"{requirement} appears twice in relates"
    relates := relates ++ [requirement]
  return { id, summary, reason, relates }

def source (d : Syntax) : CommandElabM Core.Source := withRef d do
  let k := d.getKind
  if k == ``saniwaActor then return .actor (← actorSource d)
  else if k == ``saniwaDocument then return .document (← documentSource d)
  else if k == ``saniwaRequirement then return .requirement (← requirementSource d)
  else if k == ``saniwaDesignDecision then return .designDecision (← designDecisionSource d)
  else throwError "internal error: this declaration has no core form"

private structure Visit where
  order : Array Nat := #[]
  visited : Std.HashSet Nat := {}
  cyclic : Std.HashSet Nat := {}
  cycles : Array (Syntax × List String) := #[]

private partial def visit (decls : Array Syntax) (byId : Std.HashMap String Nat) (path : List Nat)
    (i : Nat) (v : Visit) : Visit :=
  if path.contains i then
    let members := (path.takeWhile (· != i) ++ [i]).reverse
    if members.any v.cyclic.contains then v
    else
      let ids := members.map fun m => idText (decls[m]!)[1]
      let ref := (decls[path.headD i]!)[7][1]
      { v with
        cyclic := members.foldl (·.insert ·) v.cyclic
        cycles := v.cycles.push (ref, ids) }
  else if v.visited.contains i then v
  else
    let parent := (decls[i]!)[7].getArgs[1]?.bind fun ref => byId[idText ref]?
    let v := match parent with
      | some p => visit decls byId (i :: path) p v
      | none => v
    { v with visited := v.visited.insert i, order := v.order.push i }

structure SourceOrder where
  order : Array Nat
  cycles : Array (Syntax × List String)

def sourceOrder (decls : Array Syntax) : SourceOrder :=
  let indices (kind : SyntaxNodeKind) : List Nat :=
    (List.range decls.size).filter fun i => (decls[i]!).getKind == kind
  let requirements := indices ``saniwaRequirement
  let byId : Std.HashMap String Nat := requirements.foldl (init := {}) fun byId i =>
    byId.insertIfNew (idText (decls[i]!)[1]) i
  let v := requirements.foldl (init := {}) fun v i => visit decls byId [] i v
  { order :=
      (indices ``saniwaActor ++ indices ``saniwaDocument).toArray ++
        v.order.filter (!v.cyclic.contains ·) ++ (indices ``saniwaDesignDecision).toArray
    cycles := v.cycles }

end Saniwa.ToCore
