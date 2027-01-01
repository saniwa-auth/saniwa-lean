import Saniwa.ToCore.Decl
import Saniwa.ToCore.Vocabulary
import Saniwa.External.Grammar
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

private def externalTy (stx : Syntax) : M Ty := do
  let ty ← tyOf stx
  let env ← getEnv
  if let some event := (Core.namedIn ty).find? (eventOf env · |>.isSome) then
    throwErrorAt stx s!"an external function cannot take or return an event: {event}"
  storedTy stx

private def failureTy (name : Ident) : M Ty := do
  let env ← getEnv
  let ty ← tyOfName name
  let .named n := ty
    | throwErrorAt name
        s!"the failure type of an external function must be a named type, not {Core.showTy ty}"
  if (eventOf env n).isSome then
    throwErrorAt name s!"an external function cannot take or return an event: {n}"
  return ty

def trExternal (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let name := declName d
  if (stateTy env name).isSome then
    throwErrorAt d[1] s!"the name duplicates a state variable: {name}"
  if d[2].getArgs.isEmpty then
    throwErrorAt d[1]
      s!"external function {name} needs at least one parameter. Use const for a fixed value"
  let mut params : Array Core.Binder := #[]
  for b in d[2].getArgs do
    let param := nameOf b[1]
    if params.any (·.name == param) then throwErrorAt b[1] s!"duplicate parameter name: {param}"
    checkName {} b[1] param
    if b[4].getNumArgs != 0 then
      throwErrorAt b[4] "a parameter of an external function cannot have a condition"
    params := params.push (← newBinder {} b[1] param (← externalTy b[3]))
  let ok ← externalTy d[4]
  let failure ← (d[5].getArgs[1]?).mapM fun i => failureTy ⟨i⟩
  let some basis := markOf d[6]
    | throwErrorAt d[1]
        s!"external function {name} needs a basis. Write [ID] after the result type"
  let summary ← summaryOf d[1] d[7]
  if summary.isEmpty then throwErrorAt d[7] "the summary is empty"
  return .external { ref := d, name, params, ok, failure, summary, basis }

end Saniwa.ToCore
