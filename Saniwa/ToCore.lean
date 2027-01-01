import Saniwa.ToCore.Decl
import Saniwa.ToCore.Vocabulary
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

def decl (d : Syntax) (failedHandlers : List String := []) (awaited : List String := [])
    (failed : List String := []) : CommandElabM Core.Decl :=
  withRef d do
  let k := d.getKind
  if [``saniwaTransition, ``saniwaAction, ``saniwaAttack, ``saniwaInvariant, ``saniwaOn,
      ``saniwaGroup].contains k && failed.contains stateBlockLabel &&
      !(← getEnv).contains (modelName "World") then
    throwError s!"this declaration is not checked, because the definition of {stateBlockLabel} has an error"
  let translate : M Core.Decl :=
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
    else throwErrorAt d "internal error: this declaration has no core form"
  unless ([``saniwaRule, ``saniwaEvent, ``saniwaHistory] ++ vocabularyKinds).contains k do
    let env ← getEnv
    if let some (field, type) := unsupportedStateField env then
      let shown ← liftTermElabM (Meta.ppExpr type)
      throwError s!"the state field {field} has a type that is not supported: {shown}"
  translate.run' { failedHandlers, failed, awaited }

end Saniwa.ToCore
