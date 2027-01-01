import Saniwa.ToCore.Decl
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

def decl (d : Syntax) (failedHandlers : List String := []) (awaited : List String := []) :
    CommandElabM Core.Decl :=
  withRef d do
  let k := d.getKind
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
    else throwErrorAt d "internal error: this declaration has no core form"
  unless [``saniwaRule, ``saniwaEvent, ``saniwaHistory].contains k do
    let env ← getEnv
    if let some (field, type) := unsupportedStateField env then
      let shown ← liftTermElabM (Meta.ppExpr type)
      throwError s!"the state field {field} has a type that is not supported: {shown}"
  translate.run' { failedHandlers, awaited }

end Saniwa.ToCore
