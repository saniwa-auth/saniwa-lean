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

initialize entryExt : SimplePersistentEnvExtension Entry (List Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s ++ [e]
    addImportedFn := fun as => as.foldl (fun s a => s ++ a.toList) []
  }

def knownIds (env : Environment) (kind : IdKind) : List String :=
  (entryExt.getState env).filterMap fun
    | .knownId k id => if k == kind then some id else none
    | _ => none

def registerIds (kind : IdKind) (ids : Array Syntax) : CommandElabM Unit := do
  for stx in ids do
    let id := stx[0].getAtomVal
    if (knownIds (← getEnv) kind).contains id then
      throwErrorAt stx s!"duplicate {kind.label} ID: {id}"
    modifyEnv fun env => entryExt.addEntry env (.knownId kind id)

syntax (name := registerRequirementIds) "register_requirement_ids " Saniwa.ruleId+ : command
syntax (name := registerDecisionIds) "register_decision_ids " Saniwa.ruleId+ : command

@[command_elab registerRequirementIds] def elabRegisterRequirementIds : CommandElab := fun stx =>
  registerIds .requirement stx[1].getArgs

@[command_elab registerDecisionIds] def elabRegisterDecisionIds : CommandElab := fun stx =>
  registerIds .decision stx[1].getArgs

end Saniwa
