import Saniwa.Core
import Saniwa.Lex
open Lean Elab Command

namespace Saniwa

inductive IdKind where
  | requirement
  | decision
  deriving Inhabited, BEq

def IdKind.label : IdKind → String
  | .requirement => "requirement"
  | .decision => "design decision"

def IdKind.command : IdKind → String
  | .requirement => "register_requirement_ids"
  | .decision => "register_decision_ids"

inductive Entry where
  | basis (id : String) (meta_ : Json)
  | knownId (kind : IdKind) (id : String)
  | core (d : Core.Decl)
  deriving Inhabited

structure EventInfo where
  name : String
  fields : List (String × Ty)
  maker : String
  deriving Inhabited

structure Registry where
  decls : Array Core.Decl := #[]
  bases : Std.HashMap String Json := {}
  requirementIds : Std.HashMap String Nat := {}
  decisionIds : Std.HashMap String Nat := {}
  rules : Std.HashMap String Core.RuleDecl := {}
  transitions : Std.HashMap String Core.TransitionDecl := {}
  events : Std.HashMap String EventInfo := {}
  made : Std.HashMap String (Array EventInfo) := {}
  history : List String := []
  handled : Std.HashSet String := {}
  groups : Std.HashMap String (List String) := {}
  clashes : Array String := #[]
  types : Std.HashMap String Core.TypeDecl := {}
  values : Std.HashMap String Core.ValueDecl := {}
  stateDeclared : Bool := false
  actors : Std.HashMap String Core.Actor := {}
  documents : Std.HashMap String Core.Document := {}
  requirements : Std.HashMap String Core.Requirement := {}
  designDecisions : Std.HashMap String Core.DesignDecision := {}
  externals : Std.HashMap String Core.ExternalDecl := {}
  historyExternals : List String := []
  handlerExternals : Std.HashMap String (List String) := {}
  deriving Inhabited

namespace Registry

def ids (r : Registry) : IdKind → Std.HashMap String Nat
  | .requirement => r.requirementIds
  | .decision => r.decisionIds

private def clash (r : Registry) (message : String) : Registry :=
  if r.clashes.contains message then r else { r with clashes := r.clashes.push message }

private def addSource (r : Registry) : Core.Source → Registry
  | .actor a =>
    if r.actors.contains a.name then r.clash s!"duplicate actor: {a.name}"
    else { r with actors := r.actors.insert a.name a }
  | .document d =>
    if r.documents.contains d.id then r.clash s!"duplicate document ID: {d.id}"
    else { r with documents := r.documents.insert d.id d }
  | .requirement q =>
    if r.requirements.contains q.id then r.clash s!"duplicate requirement ID: {q.id}"
    else { r with requirements := r.requirements.insert q.id q }
  | .designDecision d =>
    if r.designDecisions.contains d.id then r.clash s!"duplicate design decision ID: {d.id}"
    else { r with designDecisions := r.designDecisions.insert d.id d }

private def addDecl (r : Registry) (d : Core.Decl) : Registry :=
  let r := { r with decls := r.decls.push d }
  match d with
  | .rule rule =>
    let r := if r.externals.contains rule.name then r.clash s!"duplicate name: {rule.name}" else r
    { r with rules := r.rules.insertIfNew rule.name rule }
  | .transition t => { r with transitions := r.transitions.insertIfNew t.name t }
  | .event name fields maker =>
    let info : EventInfo := ⟨name, fields, maker⟩
    { r with
      events := r.events.insertIfNew name info
      made := r.made.insert maker ((r.made.getD maker #[]).push info) }
  | .history events externals =>
    if r.history.isEmpty then { r with history := events, historyExternals := externals } else r
  | .on _ event _ _ _ externals =>
    { r with
      handled := r.handled.insert event
      handlerExternals := r.handlerExternals.insertIfNew event externals }
  | .external e =>
    let r := if r.rules.contains e.name then r.clash s!"duplicate name: {e.name}" else r
    { r with externals := r.externals.insertIfNew e.name e }
  | .group name vars =>
    if r.groups.contains name then r.clash s!"duplicate group: {name}"
    else { r with groups := r.groups.insert name vars }
  | .action _ | .invariant .. | .claim .. => r
  | .typeDecl t => { r with types := r.types.insertIfNew t.name t }
  | .valueDecl v => { r with values := r.values.insertIfNew v.name v }
  | .state .. => { r with stateDeclared := true }
  | .source s => r.addSource s

def add (r : Registry) : Entry → Registry
  | .basis id meta_ =>
    if r.bases.contains id then r.clash s!"duplicate basis: {id}"
    else { r with bases := r.bases.insert id meta_ }
  | .knownId .requirement id =>
    { r with requirementIds := r.requirementIds.insert id (r.requirementIds.getD id 0 + 1) }
  | .knownId .decision id =>
    { r with decisionIds := r.decisionIds.insert id (r.decisionIds.getD id 0 + 1) }
  | .core d => r.addDecl d

end Registry

initialize entryExt : SimplePersistentEnvExtension Entry Registry ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Registry.add
    addImportedFn := fun modules => modules.foldl (fun r entries => entries.foldl Registry.add r) {}
  }

def registry (env : Environment) : Registry := entryExt.getState env

def knownIds (env : Environment) (kind : IdKind) : List String :=
  ((registry env).ids kind).keys

def declaredIds (env : Environment) : IdKind → List String
  | .requirement => (registry env).requirements.keys
  | .decision => (registry env).designDecisions.keys

def isDeclared (env : Environment) : IdKind → String → Bool
  | .requirement, id => (registry env).requirements.contains id
  | .decision, id => (registry env).designDecisions.contains id

def idProblem (env : Environment) (kind : IdKind) (id : String) : Option String :=
  if isDeclared env kind id then none else
  let table := (registry env).ids kind
  match table.getD id 0 with
  | 0 => some <|
    if table.isEmpty && (declaredIds env kind).isEmpty then
      s!"no {kind.label} IDs are registered, so {id} cannot be checked. Register the IDs with {kind.command} in a Lean module and import it before loading the model"
    else s!"unknown {kind.label} ID: {id}"
  | 1 => none
  | _ => some s!"{kind.label} ID is registered more than once: {id}"

def registerIds (kind : IdKind) (ids : Array Syntax) : CommandElabM Unit := do
  for stx in ids do
    let id := stx[0].getAtomVal
    if ((registry (← getEnv)).ids kind).contains id then
      throwErrorAt stx s!"duplicate {kind.label} ID: {id}"
    modifyEnv fun env => entryExt.addEntry env (.knownId kind id)

syntax (name := registerRequirementIds) "register_requirement_ids " Saniwa.ruleId+ : command
syntax (name := registerDecisionIds) "register_decision_ids " Saniwa.ruleId+ : command

@[command_elab registerRequirementIds] def elabRegisterRequirementIds : CommandElab := fun stx =>
  registerIds .requirement stx[1].getArgs

@[command_elab registerDecisionIds] def elabRegisterDecisionIds : CommandElab := fun stx =>
  registerIds .decision stx[1].getArgs

end Saniwa
