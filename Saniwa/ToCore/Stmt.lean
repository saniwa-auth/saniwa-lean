import Saniwa.ToCore.Expr
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

def calledRules (e : Core.Expr) : List String :=
  e.subexprs.toList.filterMap fun
    | .call _ rule _ => some rule
    | _ => none

def trRuleMatch (ctx : Ctx) (ret : Ty) (body : Syntax) : M Core.Body := withRef body do
  let env ← getEnv
  let scrutinee ← tr ctx none ⟨body[1]⟩
  let (cases, enum) : List (String × Option Ty) × Option String ← match scrutinee.ty with
    | .option i => pure ([("Some", some i), ("None", none)], none)
    | .named n => match ctorsOf env n with
      | some cs => pure (cs, some n)
      | none => throwErrorAt body[1] s!"{n} cannot be matched on"
    | .result o e =>
      resultCases body[1] o e (body[2].getArgs.toList.map fun arm => nameOf arm[0][0])
    | t => throwErrorAt body[1] s!"{Core.showTy t} cannot be matched on"
  let mut seen : List String := []
  let mut arms : Array Core.ValueArm := #[]
  for arm in body[2].getArgs do
    let pat := arm[0]
    let ctor : Ident := ⟨pat[0]⟩
    let name := nameOf ctor
    let some (_, payload) := cases.find? (·.1 == name)
      | throwErrorAt ctor s!"{Core.showTy scrutinee.ty} has no case {name}"
    if seen.contains name then complain ctor s!"duplicate case {name}"
    seen := name :: seen
    if let some n := enum then singleValue ctor n name
    let group := pat[1]
    let binder : Option Syntax := if group.getNumArgs == 0 then none else some group[1]
    if payload.isSome != binder.isSome then
      complain pat s!"wrong form for the value of case {name}"
    let named := binder.bind fun b => if b.isIdent then some b else none
    let bound ← named.mapM fun b => newBinder ctx.caps b (nameOf b) (payload.getD .bool)
    let inner := match bound, payload with
      | some b, some _ => ctx.bind b
      | _, _ => ctx
    let out ← tr inner (some ret) ⟨arm[2]⟩
    let pattern : Core.Pattern :=
      { ctor := name, payload, binder := bound, wildcard := binder.isSome && named.isNone,
        ref := ctor, text := srcText pat }
    arms := arms.push { pattern, body := out, mark := markOf arm[3] }
  let missing := (cases.map (·.1)).filter (!seen.contains ·)
  unless missing.isEmpty do
    complain body[0] s!"\"match\" is missing cases: {", ".intercalate missing}"
  return .cases body scrutinee arms

def trRuleSteps (ctx : Ctx) (ret : Ty) (records : Option String) (body : Syntax) :
    M (Core.Body × List String × List String) := do
  let env ← getEnv
  let .result okTy errTy := ret
    | throwErrorAt body[1] "a rule that uses \"require\" must write \"or <failure type>\" in its result type"
  let mut checks : Array Core.Check := #[]
  let mut recorded : Array String := #[]
  let mut unrecorded : Array String := #[]
  for st in body[0].getArgs do
    let (check, failure) ← withRef st do
      let cond ← tr ctx (some .bool) ⟨st[1]⟩
      let some value := st[3].getOptional?
        | throwErrorAt st "this \"require\" is missing \"else <failure value>\""
      if st[2].getOptional?.isNone then throwErrorAt value "missing \"else\" before the failure value"
      let failure ← trFailure errTy ⟨value[0]⟩
      let mark := markOf st[4]
      let marked := !(nodesOf st[1] (·.getKind == ``saniwaMark)).isEmpty
      let held := (calledRules cond).any fun n =>
        ((ruleOf env n).map (!·.constraints.isEmpty)).getD false
      if mark.isNone && !marked && !held then
        throwErrorAt st "this condition has no basis. Write [ID], or call a rule that has a basis"
      let record ← (st[5].getArgs[1]?).mapM fun sx => do
        let some r := records
          | throwErrorAt sx "a rule that uses \"record\" must write \"records <event type>\" in its result type"
        tr ctx (some (.named r)) ⟨sx⟩
      let check : Core.Check :=
        { ref := st, cond, negated := st[1].getKind == ``sxNot, failure, mark, record }
      return (check, nameOf value[0])
    checks := checks.push check
    if records.isSome then
      if check.record.isSome then recorded := recorded.push failure
      else unrecorded := unrecorded.push failure
  let result ← tr ctx (some okTy) ⟨body[2]⟩
  return (.steps checks result, recorded.toList, unrecorded.toList)

def bindValue (bound : Core.Binder) (value : Core.Expr) : Core.Bind :=
  match value with
  | .mapGet _ map key => .letKey bound map key
  | .marked i mark body => match bindValue bound body with
    | .letKey b map key => .letKey b (.marked { i with ty := map.ty } mark map) key
    | _ => .let_ bound value
  | _ => .let_ bound value

def writable (ctx : Ctx) (ref : Syntax) (name : String) : M Ty := do
  let env ← getEnv
  let some found := lookupName env ctx ref name
    | awaitValue ref name
      throwErrorAt ref s!"undefined state variable: {name}"
  unless (stateTy env name).isSome do
    throwErrorAt ref s!"{name} is not a state variable, so it cannot be updated"
  return found.ty

def claimWrite (ref : Syntax) (path : Path) (v : String) : M Path := do
  if path.written.contains v then
    throwErrorAt ref s!"{v} is updated twice on the same path. Update each state variable once per path"
  return { path with written := v :: path.written }

partial def trStmts (ctx : Ctx) (path : Path) : List Syntax → M (Array Core.Stmt)
  | [] => return #[]
  | st :: rest => surveyed (do
        surveyParts (fun part => discard <| tr ctx none part) st
        trStmts ctx path rest) <| withRef st do
    let env ← getEnv
    let k := st.getKind
    let last (what : String) : M Unit := do
      unless rest.isEmpty do throwErrorAt rest.head! s!"no statement is allowed after {what}"
    let then_ (s : Core.Stmt) (path : Path) : M (Array Core.Stmt) :=
      return #[s] ++ (← trStmts ctx path rest)
    if k == ``stmtLet then
      throwErrorAt st "write all \"let\" statements at the start of the transition"
    else if k == ``stmtRequire then
      let cond ← tr ctx (some .bool) ⟨st[1]⟩
      then_ (.require st cond) path
    else if k == ``stmtAssign then
      let name := nameOf st[0]
      let ty ← writable ctx st[0] name
      let path ← claimWrite st[0] path name
      let value ← tr ctx (some ty) ⟨st[2]⟩
      then_ (.write st name ty (.assign value)) path
    else if k == ``stmtPut then
      let name := nameOf st[0]
      let ty ← writable ctx st[0] name
      let .map kt vt := ty
        | throwErrorAt st[0] s!"\"[...] :=\" applies to a Map, but {name} is {Core.showTy ty}"
      let path ← claimWrite st[0] path name
      let key ← tr ctx (some kt) ⟨st[2]⟩
      let value ← tr ctx (some vt) ⟨st[5]⟩
      then_ (.write st name ty (.put key value)) path
    else if k == ``stmtAdd then
      let name := nameOf st[0]
      let ty ← writable ctx st[0] name
      let .set elem := ty
        | throwErrorAt st[0] s!"\"+=\" applies to a Set, but {name} is {Core.showTy ty}"
      let path ← claimWrite st[0] path name
      let item ← tr ctx (some elem) ⟨st[2]⟩
      let cond ← (st[3].getArgs[1]?).mapM fun c => tr ctx (some .bool) ⟨c⟩
      then_ (.write st name ty (.insert item cond)) path
    else if k == ``stmtApply then
      last "\"apply\""
      unless ctx.caps.apply do throwErrorAt st "\"apply\" is allowed only in a transition"
      let name := nameOf st[1]
      let some value := lookupName env ctx st[1] name
        | awaitValue st[1] name
          throwErrorAt st[1] s!"undefined name: {name}"
      let .named event := value.ty
        | throwErrorAt st[1] "\"apply\" takes the value of an event that happened"
      unless (eventOf env event).isSome do
        throwErrorAt st[1] "\"apply\" takes the value of an event that happened"
      unless handles env event do
        requireHandler st event
        if (← get).failedHandlers.contains event then
          throwErrorAt st[1]
            s!"this declaration is not checked, because the definition of on {event} has an error"
        throwErrorAt st[1]
          s!"how {event} changes the state is not declared. Write \"on {event}\" first"
      unless path.written.isEmpty && !path.hooked do
        throwErrorAt st "no other state variable can be updated on the same path as \"apply\""
      unless (historyEvents env).contains event do
        throwErrorAt st[1] s!"{event} is not listed in history"
      return #[.apply st event value]
    else if k == ``stmtDisabled then
      last "\"disabled\""
      return #[.disabled st]
    else if k == ``stmtHook then
      if ctx.caps.additional then throwErrorAt st "\"also(...)\" is allowed only in a transition"
      if ctx.caps.also && path.hooked then
        throwErrorAt st "\"also(...)\" appears twice on the same path"
      let arg ← trName ctx none ⟨st[2]⟩
      if ctx.caps.also then
        match (← get).hookTy with
        | some ty =>
          unless ty == arg.ty do complain st[2] "\"also(...)\" receives values of different types"
        | none => modify fun s => { s with hookTy := some arg.ty }
      then_ (.also st arg) { path with hooked := true }
    else if k == ``stmtMatch then
      last "\"match\""
      return #[← trMatch st]
    else if k == ``stmtRun then
      last "\"run\""
      if ctx.caps.additional then
        throwErrorAt st "\"run\" is not allowed inside the additional updates"
      return #[← trRun st]
    else throwErrorAt st "this statement is not allowed here"
where
  trMatch (st : Syntax) : M Core.Stmt := do
    let env ← getEnv
    let scrutinee ← tr ctx none ⟨st[1]⟩
    let unitCases (name : String) : M (List (String × Option Ty)) := do
      let some cs := ctorsOf env name | throwErrorAt st[1] s!"{name} cannot be matched on"
      return cs
    let written := st[2].getArgs.toList.flatMap fun arm =>
      let pat := arm[0][0]
      if pat.getKind == `null then pat.getSepArgs.toList.map nameOf
      else [if pat[0].isAtom then atomText pat[0] else nameOf pat[0]]
    let (cases, enum) ← match scrutinee.ty with
      | .result o e => resultCases st[1] o e written
      | .outcome o (.named e) r fs => do
        let cs ← unitCases e
        pure (("ok", some o) ::
          cs.map fun (c, payload) => (c, if fs.contains c then some (Ty.named r) else payload),
          some e)
      | .named n => pure (← unitCases n, some n)
      | .option t => pure ([("Some", some t), ("None", none)], none)
      | t => throwErrorAt st[1] s!"{Core.showTy t} cannot be matched on"
    let mut arms : Array (Core.Pattern × Array Core.Stmt) := #[]
    for arm in st[2].getArgs do
      let pat := arm[0][0]
      let heads : List (Syntax × Option Syntax) :=
        if pat.getKind == `null then pat.getSepArgs.toList.map fun i => (i, none)
        else [(pat[0], some pat[1])]
      for (head, binder) in heads do
        let name := if head.isAtom then atomText head else nameOf head
        let some (_, ty) := cases.find? (·.1 == name)
          | throwErrorAt head s!"{Core.showTy scrutinee.ty} has no case {name}"
        if arms.any (·.1.ctor == name) then throwErrorAt head s!"duplicate case {name}"
        if let some e := enum then singleValue head e name
        if ty.isSome && binder.isNone then
          throwErrorAt head s!"case {name} carries a value. Write a name to receive it after {name}"
        if ty.isNone && binder.isSome then throwErrorAt head s!"case {name} carries no value"
        let bound ← match binder, ty with
          | some b, some t => some <$> newBinder ctx.caps b (nameOf b) t
          | _, _ => pure none
        let text := name ++ ((bound.map (" " ++ ·.name)).getD "")
        let body ← trStmts { ctx with locals := bound.toList ++ ctx.locals } path
          arm[2].getArgs.toList
        arms := arms.push ({ ctor := name, payload := ty, binder := bound, ref := head, text }, body)
    let missing := (cases.map (·.1)).filter fun c => !arms.any (·.1.ctor == c)
    unless missing.isEmpty do
      complain st[0] s!"\"match\" is missing cases: {", ".intercalate missing}"
    let ordered := cases.filterMap fun c => arms.find? (·.1.ctor == c.1)
    return .cases st scrutinee ordered.toArray
  trRun (st : Syntax) : M Core.Stmt := do
    let env ← getEnv
    let head := st[1]
    let name := nameOf head
    let some t := transitionOf env name
      | await { key := .fn name, ref := head }
        throwErrorAt head s!"undefined transition: {name}"
    unless path.written.isEmpty && !path.hooked do
      throwErrorAt st "no statement that updates a state variable is allowed before \"run\""
    let args := st[3].getSepArgs
    unless args.size == t.params.size do
      throwErrorAt head s!"{name} takes {t.params.size} arguments, but {args.size} are given"
    let mut values : Array Core.Expr := #[]
    for h : i in [0:args.size] do
      values := values.push (← tr ctx (t.paramTys[i]?) ⟨args[i]⟩)
    let also := st[5].getOptional?
    let extra ← match t.hookTy, also with
      | none, some a => throwErrorAt a s!"{name} does not accept additional updates"
      | none, none => pure none
      | some ty, none => pure (some (← freshBinder .missing "unused" ty, #[]))
      | some ty, some a =>
        let bound ← newBinder ctx.caps a[2] (nameOf a[2]) ty
        let inner : Ctx := { ctx.bind bound with caps := ctx.caps.additionalUpdates }
        let body ← trStmts inner {} a[5].getArgs.toList
        for v in Core.Stmt.writes body do
          if t.hookWrites.contains v then
            throwErrorAt st s!"{name} also updates {v}, so the additional updates cannot write it"
        pure (some (bound, body))
    return .run st name values extra

partial def trLets (ctx : Ctx) (binds : Array Core.Bind) :
    List Syntax → M (Ctx × Array Core.Bind × List Syntax)
  | [] => return (ctx, binds, [])
  | st :: rest =>
    if st.getKind == ``stmtLet then withRef st do
      let name := nameOf st[1]
      checkName ctx.caps st[1] name
      let value ← tr ctx none ⟨st[3]⟩
      let bound ← newBinder ctx.caps st[1] name value.ty
      trLets (ctx.bind bound) (binds.push (bindValue bound value)) rest
    else return (ctx, binds, st :: rest)

end Saniwa.ToCore
