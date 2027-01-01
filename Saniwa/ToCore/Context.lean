import Saniwa.Core
import Saniwa.Env
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

structure Caps where
  state : Bool := false
  reservesStateNames : Bool := false
  happened : List String := []
  guardedCalls : Bool := false
  makes : Option String := none
  also : Bool := false
  apply : Bool := false
  additional : Bool := false
  closed : Bool := false

def Caps.value : Caps := { closed := true }

def Caps.rule (name : String) : Caps := { guardedCalls := true, makes := some name }

def Caps.transitionParams : Caps := { reservesStateNames := true }

def Caps.transition : Caps :=
  { state := true, reservesStateNames := true, guardedCalls := true, also := true, apply := true }

def Caps.action : Caps := { state := true, reservesStateNames := true }

def Caps.handler : Caps := { state := true, reservesStateNames := true }

def Caps.invariant (happened : List String) : Caps :=
  { state := true, reservesStateNames := true, happened }

def Caps.claim : Caps := { state := true }

def Caps.additionalUpdates (caps : Caps) : Caps :=
  { caps with also := false, apply := false, additional := true }

structure Ctx where
  caps : Caps
  locals : List Core.Binder := []

def Ctx.bind (ctx : Ctx) (b : Core.Binder) : Ctx := { ctx with locals := b :: ctx.locals }

structure St where
  fresh : Nat := 0
  hookTy : Option Ty := none
  failedHandlers : List String := []
  failed : List String := []
  awaited : List String := []

initialize awaitedCallId : InternalExceptionId ← registerInternalExceptionId `Saniwa.awaitedCall

abbrev M := StateT St CommandElabM

structure Path where
  written : List String := []
  hooked : Bool := false

inductive Constant where
  | ctor (type : String) (payload : Option Ty)
  | bool (value : Bool)
  | nothing
  | extern (ty : Ty)
  | value (ty : Ty)

def complain (ref : Syntax) (msg : String) : M Unit := do
  unless (← leanOnly) do throwErrorAt ref msg

def requireSound (ref : Syntax) (name : String) : M Unit := do
  if (← get).failed.contains name then
    throwErrorAt ref
      s!"this declaration is not checked, because the definition of {name} has an error"

def expect (ref : Syntax) (want : Option Ty) (got : Ty) : M Unit := do
  if let some w := want then
    unless w == got do
      complain ref
        s!"type mismatch: this position needs {Core.showTy w}, but the expression is {Core.showTy got}"

partial def nodesOf (stx : Syntax) (p : Syntax → Bool) : Array Syntax :=
  let here := if p stx then #[stx] else #[]
  stx.getArgs.foldl (fun acc a => acc ++ nodesOf a p) here

def callHeads (d : Syntax) : List Syntax :=
  (nodesOf d fun s => s.getKind == ``stmtRun ||
      (s.getNumArgs == 4 && s[0].isIdent && atomText s[1] == "(")).toList.map
    fun s => if s.getKind == ``stmtRun then s[1] else s[0]

def stateTy (env : Environment) (n : String) : Option Ty :=
  ((stateFields env).find? (·.1 == n)).map (·.2)

def fieldTy (fields : List (String × Ty)) (n : String) : Option Ty :=
  (fields.find? (·.1 == n)).map (·.2)

def checkName (caps : Caps) (ref : Syntax) (name : String) : M Unit := do
  if name.toList.any Char.isWhitespace then throwErrorAt ref s!"a name cannot contain spaces: {name}"
  if caps.reservesStateNames && (stateTy (← getEnv) name).isSome then
    throwErrorAt ref s!"the name duplicates a state variable: {name}"

def freshBinder (ref : Syntax) (name : String) (ty : Ty) : M Core.Binder :=
  modifyGet fun s => ({ id := s.fresh, name, ty, ref }, { s with fresh := s.fresh + 1 })

def newBinder (caps : Caps) (ref : Syntax) (name : String) (ty : Ty) : M Core.Binder := do
  checkName caps ref name
  freshBinder ref name ty

def singleValue (ref : Syntax) (type name : String) : M Unit := do
  if let some (.ctorInfo c) := (← getEnv).find? (modelName type ++ Name.mkSimple name) then
    if c.numFields > 1 then
      throwErrorAt ref s!"case {name} carries more than one value, so it cannot be matched on"

def lookupName (env : Environment) (ctx : Ctx) (ref : Syntax) (name : String) :
    Option Core.Expr :=
  match ctx.locals.find? (·.name == name) with
  | some b => some (.var { ty := b.ty, ref } b)
  | none =>
    if ctx.caps.state then (stateTy env name).map fun ty => .state { ty, ref } name else none

def constantOf (env : Environment) (want : Option Ty) (name : String) : Option Constant :=
  let ofType : Option Constant := match want with
    | some (.named n) =>
      (ctorsOf env n).bind fun cs => (cs.find? (·.1 == name)).map fun c => .ctor n c.2
    | _ => none
  ofType <|>
    if name == "true" || name == "false" then some (.bool (name == "true"))
    else if name == "None" then some .nothing
    else match externOf env name with
      | some ([], t) => some (.extern t)
      | _ => (valueOf env name).map fun v => .value v.ty

end Saniwa.ToCore
