import Saniwa.ToCore.Decl
import Saniwa.ToCore.Vocabulary
import Saniwa.External.ToCore
import Saniwa.External.Uses
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

private def translator (d : Syntax) : M Core.Decl :=
  let k := d.getKind
  if k == ``saniwaRule then trRule d
  else if k == ``saniwaTransition then trTransition d
  else if k == ``saniwaAction || k == ``saniwaAttack then trAction d
  else if k == ``saniwaInvariant then trInvariant d
  else if k == ``saniwaClaim then trClaim d
  else if k == ``saniwaEvent then trEvent d
  else if k == ``saniwaHistory then trHistory d
  else if k == ``saniwaGroup then trGroup d
  else if k == ``saniwaOn then trOn d
  else if typeDeclKinds.contains k then trTypeDecl d
  else if valueDeclKinds.contains k then trValue d
  else if k == ``saniwaState then trState d
  else if k == ``saniwaExternal then trExternal d
  else throwErrorAt d "internal error: this declaration has no core form"

private def checked (d : Syntax) (failed : List String) : M Core.Decl := do
  requireStateBlock d
  requireOwnEvents d
  let k := d.getKind
  unless ← surveying do
    if [``saniwaTransition, ``saniwaAction, ``saniwaAttack, ``saniwaInvariant, ``saniwaOn,
        ``saniwaGroup].contains k && failed.contains stateBlockLabel &&
        !(← getEnv).contains (modelName "World") then
      throwError s!"this declaration is not checked, because the definition of {stateBlockLabel} has an error"
    unless ([``saniwaRule, ``saniwaEvent, ``saniwaHistory, ``saniwaExternal] ++
        vocabularyKinds).contains k do
      let env ← getEnv
      if let some (field, type) := unsupportedStateField env then
        let shown ← liftTermElabM (Meta.ppExpr type)
        throwError s!"the state field {field} has a type that is not supported: {shown}"
  translator d

structure Request where
  decl : Syntax
  outlook : Outlook
  failed : List String := []
  failedHandlers : List String := []

private def initial (r : Request) (missing : IO.Ref (Array Awaited)) : St :=
  { failedHandlers := r.failedHandlers, failed := r.failed, outlook := r.outlook, missing
    self := if r.decl.getKind == ``saniwaRule then some (declName r.decl) else none
    inEvent := r.decl.getKind == ``saniwaEvent }

/-- Every declaration that the translation waits for. -/
def survey (r : Request) : CommandElabM (Array Awaited) := withRef r.decl do
  let missing ← IO.mkRef #[]
  let earlier := (← get).messages
  try
    let request := { r with outlook := { r.outlook with survey := true } }
    discard <| (checked r.decl r.failed).run' (initial request missing)
  catch _ => pure ()
  finally modify fun s => { s with messages := earlier }
  missing.get

inductive Translation where
  | done (core : Core.Decl) (claimConstants : List String)
  | waiting (needed : Awaited)

/-- Translates a declaration without registering anything. -/
def attempt (r : Request) : CommandElabM Translation := withRef r.decl do
  let missing ← IO.mkRef #[]
  try
    let (core, st) ← (checked r.decl r.failed).run (initial r missing)
    return .done (withExternals (← getEnv) core) st.constants
  catch
    | ex@(.internal id _) =>
      let some needed := (← missing.get)[0]? | throw ex
      unless id == awaitId do throw ex
      return .waiting needed
    | ex =>
      -- An error is reported only after everything that the declaration waits for exists.
      let some needed := (← survey r)[0]? | throw ex
      return .waiting needed

end Saniwa.ToCore
