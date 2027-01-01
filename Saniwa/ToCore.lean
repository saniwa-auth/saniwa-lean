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

private structure Ctx where
  caps : Caps
  locals : List Core.Binder := []

private def Ctx.bind (ctx : Ctx) (b : Core.Binder) : Ctx := { ctx with locals := b :: ctx.locals }

private structure St where
  fresh : Nat := 0
  hookTy : Option Ty := none
  failedHandlers : List String := []

private abbrev M := StateT St CommandElabM

private structure Path where
  written : List String := []
  hooked : Bool := false

private inductive Constant where
  | ctor (type : String) (payload : Option Ty)
  | bool (value : Bool)
  | nothing
  | extern (ty : Ty)

private def complain (ref : Syntax) (msg : String) : M Unit := do
  unless (← leanOnly) do throwErrorAt ref msg

private def expect (ref : Syntax) (want : Option Ty) (got : Ty) : M Unit := do
  if let some w := want then
    unless w == got do
      complain ref
        s!"type mismatch: this position needs {Core.showTy w}, but the expression is {Core.showTy got}"

private partial def nodesOf (stx : Syntax) (p : Syntax → Bool) : Array Syntax :=
  let here := if p stx then #[stx] else #[]
  stx.getArgs.foldl (fun acc a => acc ++ nodesOf a p) here

private def callHeads (d : Syntax) : List Syntax :=
  (nodesOf d fun s => s.getKind == ``stmtRun ||
      (s.getNumArgs == 4 && s[0].isIdent && atomText s[1] == "(")).toList.map
    fun s => if s.getKind == ``stmtRun then s[1] else s[0]

private def stateTy (env : Environment) (n : String) : Option Ty :=
  ((stateFields env).find? (·.1 == n)).map (·.2)

private def fieldTy (fields : List (String × Ty)) (n : String) : Option Ty :=
  (fields.find? (·.1 == n)).map (·.2)

private def handlerDeclared (env : Environment) (event : String) : Bool :=
  env.contains (Name.str (subjectName event) "apply") ||
    (coreDecls env).any fun
      | .on _ e .. => e == event
      | _ => false

private def checkName (caps : Caps) (ref : Syntax) (name : String) : M Unit := do
  if name.toList.any Char.isWhitespace then throwErrorAt ref s!"a name cannot contain spaces: {name}"
  if caps.reservesStateNames && (stateTy (← getEnv) name).isSome then
    throwErrorAt ref s!"the name duplicates a state variable: {name}"

private def freshBinder (ref : Syntax) (name : String) (ty : Ty) : M Core.Binder :=
  modifyGet fun s => ({ id := s.fresh, name, ty, ref }, { s with fresh := s.fresh + 1 })

private def newBinder (caps : Caps) (ref : Syntax) (name : String) (ty : Ty) : M Core.Binder := do
  checkName caps ref name
  freshBinder ref name ty

private def singleValue (ref : Syntax) (type name : String) : M Unit := do
  if let some (.ctorInfo c) := (← getEnv).find? (modelName type ++ Name.mkSimple name) then
    if c.numFields > 1 then
      throwErrorAt ref s!"case {name} carries more than one value, so it cannot be matched on"

private def lookupName (env : Environment) (ctx : Ctx) (ref : Syntax) (name : String) :
    Option Core.Expr :=
  match ctx.locals.find? (·.name == name) with
  | some b => some (.var { ty := b.ty, ref } b)
  | none =>
    if ctx.caps.state then (stateTy env name).map fun ty => .state { ty, ref } name else none

private def constantOf (env : Environment) (want : Option Ty) (name : String) : Option Constant :=
  let ofType : Option Constant := match want with
    | some (.named n) =>
      (ctorsOf env n).bind fun cs => (cs.find? (·.1 == name)).map fun c => .ctor n c.2
    | _ => none
  ofType <|>
    if name == "true" || name == "false" then some (.bool (name == "true"))
    else if name == "None" then some .nothing
    else match externOf env name with
      | some ([], t) => some (.extern t)
      | _ => none

private def trName (ctx : Ctx) (want : Option Ty) (x : Ident) : M Core.Expr := do
  let env ← getEnv
  let parts := x.getId.components.map (·.toString (escape := false))
  let head :: rest := parts | throwErrorAt x "missing name"
  if let some start := lookupName env ctx x head then
    let mut e := start
    for f in rest do
      let found : Option Ty := match e.ty with
        | .named n => (recordFields env n).bind (fieldTy · f)
        | _ => none
      match found with
      | some ty => e := .field { ty, ref := x } e f
      | none =>
        complain x s!"{Core.showTy e.ty} has no field {f}"
        e := .raw { ty := e.ty, ref := x } f (some e)
    expect x want e.ty
    return e
  if rest.isEmpty then
    match constantOf env want head with
    | some (.ctor n payload) =>
      if payload.isSome then complain x s!"{head} needs a value. Write {head}(...)"
      return .ctor { ty := .named n, ref := x } n head none
    | some (.bool value) =>
      expect x want .bool
      return .bool { ty := .bool, ref := x } value
    | some .nothing =>
      let some (.option i) := want | throwErrorAt x "cannot determine the type of None"
      return .none { ty := .option i, ref := x }
    | some (.extern t) =>
      expect x want t
      return .extern { ty := t, ref := x } head #[]
    | none => pure ()
  match want with
  | some (.named n) =>
    if (ctorsOf env n).isSome then complain x s!"{n} has no value {head}"
    else complain x s!"undefined name: {x.getId}"
  | _ => complain x s!"undefined name: {x.getId}"
  return .raw { ty := want.getD .bool, ref := x } head none

private def trFailure (errTy : Ty) (v : Ident) : M Core.Expr := do
  let env ← getEnv
  let .named n := errTy | throwErrorAt v "the failure type must be an enumerated type"
  let cs := (ctorsOf env n).getD []
  let name := nameOf v
  match cs.find? (·.1 == name) with
  | some (_, none) => return .ctor { ty := errTy, ref := v } n name none
  | _ =>
    complain v
      s!"{n} has no failure value {name}. The allowed values are {", ".intercalate (cs.map (·.1))}"
    return .raw { ty := errTy, ref := mkIdent (modelName n ++ Name.mkSimple name) } name none

private partial def tr (ctx : Ctx) (want : Option Ty) (stx : TSyntax `sx) : M Core.Expr :=
  withRef stx do
  let env ← getEnv
  match stx with
  | `(sx| ($e)) => return (← tr ctx want e).parenthesized stx
  | `(sx| $f:ident($as,*)) => trCall f as.getElems
  | `(sx| $m:ident[$k]) =>
    let m ← trName ctx none m
    let .map kt vt := m.ty
      | throwErrorAt stx s!"\"[...]\" applies to a Map, but this expression is {Core.showTy m.ty}"
    let k ← tr ctx (some kt) k
    expect stx want vt
    return .mapGet { ty := vt, ref := stx } m k
  | `(sx| $x:ident) => trName ctx want x
  | `(sx| not $a) =>
    let a ← tr ctx (some .bool) a
    expect stx want .bool
    return .not { ty := .bool, ref := stx } a
  | `(sx| $a and $b) =>
    let (a, b) ← boolOperands a b
    return .and { ty := .bool, ref := stx } a b
  | `(sx| $a implies $b) =>
    let (a, b) ← boolOperands a b
    return .implies { ty := .bool, ref := stx } a b
  | `(sx| $a = $b) =>
    let a ← tr ctx none a
    let b ← tr ctx (some a.ty) b
    expect stx want .bool
    return .eq { ty := .bool, ref := stx } a b
  | `(sx| $a < $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    expect stx want .bool
    return .lt { ty := .bool, ref := stx } a b
  | `(sx| $a in $s) => membership a s false
  | `(sx| $a not in $s) => membership a s true
  | `(sx| $a + $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx none b
    let isDuration := b.ty == .named "Duration"
    unless isDuration do expect stx.raw[2] (some .int) b.ty
    expect stx want .int
    return .add { ty := .int, ref := stx } a b isDuration
  | `(sx| $a is $c:ident($v:ident) where $body) =>
    unless c.getId == `Some do complain c "write Some(name) after \"is\""
    let a ← tr ctx none a
    let inner ← match a.ty with
      | .option i => pure i
      | t =>
        complain stx.raw[0]
          s!"\"is Some(...)\" applies to an Option value, but this expression is {Core.showTy t}"
        pure t
    let bound ← newBinder ctx.caps v (nameOf v) inner
    let body ← tr (ctx.bind bound) (some .bool) body
    expect stx want .bool
    return .isSome { ty := .bool, ref := stx } a bound body
  | `(sx| $t with $f:ident : $v) =>
    let t ← tr ctx want t
    let .named n := t.ty | throwErrorAt stx.raw[0] "\"with\" applies to a record value"
    if (eventOf env n).isSome then
      throwErrorAt stx.raw[0] s!"{n} is an event that already happened, so it cannot be modified"
    let fname := nameOf f
    let fty := fieldTy ((fieldsOf env n).getD []) fname
    if fty.isNone then complain f s!"{n} has no field {fname}"
    let v ← tr ctx fty v
    return .update { ty := t.ty, ref := stx } t fname f v
  | `(sx| ok $v) =>
    let some (.result o e) := want | throwErrorAt stx "\"ok\" is not allowed here"
    let v ← tr ctx (some o) v
    return .ok { ty := .result o e, ref := stx } v
  | `(sx| error $v:ident) =>
    let some (.result o e) := want | throwErrorAt stx "\"error\" is not allowed here"
    let f ← trFailure e v
    return .error { ty := .result o e, ref := stx } f
  | _ =>
    let raw := stx.raw
    if raw.getKind == ``sxProj then trProj raw
    else if raw.getNumArgs == 4 && atomText raw[1] == "{" then trRecord raw
    else if atomText raw[0] == "for" then
      expect raw want .bool
      trForAll ctx raw raw[2].getSepArgs.toList raw[4]
    else if atomText raw[0] == "if" then trIf raw
    else throwErrorAt stx "this form of expression is not allowed here"
where
  boolOperands (a b : TSyntax `sx) : M (Core.Expr × Core.Expr) := do
    let a ← tr ctx (some .bool) a
    let b ← tr ctx (some .bool) b
    expect stx want .bool
    return (a, b)
  membership (a s : TSyntax `sx) (negated : Bool) : M Core.Expr := do
    let s ← tr ctx none s
    let (elem, set) ← match s.ty with
      | .set e => pure (e, s)
      | .map k _ => pure (k, Core.Expr.mapKeys { ty := .set k, ref := stx } s)
      | t => throwError
          "the right side of \"in\" must be a Set or a Map, but this expression is {Core.showTy t}"
    let a ← tr ctx (some elem) a
    expect stx want .bool
    let found := Core.Expr.contains { ty := .bool, ref := stx } set a
    if negated then return .not { ty := .bool, ref := stx } found
    return found
  trProj (raw : Syntax) : M Core.Expr := do
    let env ← getEnv
    let target ← tr ctx none ⟨raw[0]⟩
    let f := nameOf raw[2]
    let found : Option Ty := match target.ty with
      | .named n => (recordFields env n).bind (fieldTy · f)
      | _ => none
    let some ft := found | throwErrorAt raw[2] s!"{Core.showTy target.ty} has no field {f}"
    expect raw want ft
    return .field { ty := ft, ref := raw } target f
  trForAll (ctx : Ctx) (whole : Syntax) (ranges : List Syntax) (body : Syntax) : M Core.Expr := do
    match ranges with
    | [] => tr ctx (some .bool) ⟨body⟩
    | r :: rest =>
      let s ← tr ctx none ⟨r[2]⟩
      let .set elem := s.ty
        | throwErrorAt r[2]
            s!"the range of \"for all\" must be a Set, but this expression is {Core.showTy s.ty}"
      let bound ← newBinder ctx.caps r[0] (nameOf r[0]) elem
      let inner ← trForAll (ctx.bind bound) whole rest body
      return .forAll { ty := .bool, ref := whole } bound s inner
  trIf (raw : Syntax) : M Core.Expr := do
    let c ← tr ctx (some .bool) ⟨raw[1]⟩
    let a ← tr ctx want ⟨raw[4]⟩
    let b ← tr ctx (some a.ty) ⟨raw[6]⟩
    return .ite { ty := a.ty, ref := raw } c (markOf raw[2]) a b
  trCall (f : Ident) (args : Array (TSyntax `sx)) : M Core.Expr := do
    let env ← getEnv
    let name := nameOf f
    let info (ty : Ty) : Core.Info := { ty, ref := stx }
    let arity (n : Nat) : M Unit := do
      unless args.size == n do
        throwErrorAt f s!"{name} takes {n} arguments, but {args.size} are given"
    if name == "Some" then
      arity 1
      let inner := match want with | some (.option i) => some i | _ => none
      let a ← tr ctx inner args[0]!
      expect f want (.option a.ty)
      return .some (info (.option a.ty)) a
    if name == "keys" then
      arity 1
      let m ← tr ctx none args[0]!
      let .map k _ := m.ty
        | throwErrorAt f s!"keys applies to a Map, but this expression is {Core.showTy m.ty}"
      expect f want (.set k)
      return .mapKeys (info (.set k)) m
    if name == "happened" then
      arity 1
      let event := args[0]!.raw[0].getId.toString (escape := false)
      unless ctx.caps.happened.contains event do
        throwErrorAt f
          s!"\"happened\" is used only inside an invariant, on an event listed in history: {event}"
      expect f want (.set (.named event))
      return .happened (info (.set (.named event))) event
    if name == "put" then
      arity 3
      let m ← tr ctx want args[0]!
      let .map kt vt := m.ty
        | throwErrorAt f s!"put applies to a Map, but this expression is {Core.showTy m.ty}"
      let k ← tr ctx (some kt) args[1]!
      let v ← tr ctx (some vt) args[2]!
      return .mapPut (info m.ty) m k v
    if let some (.named n) := want then
      if let some cs := ctorsOf env n then
        if let some (_, some payload) := cs.find? (·.1 == name) then
          arity 1
          let a ← tr ctx (some payload) args[0]!
          return .ctor (info (.named n)) n name (some a)
    let (params, ret, isRule, guarded) ← match ruleOf env name with
      | some d => pure (d.paramTys, d.sigTy, true, d.guarded)
      | none => match externOf env name with
        | some (ps, r) => pure (ps, r, false, false)
        | none => throwErrorAt f s!"undefined rule or function: {name}"
    unless params.length == args.size do
      complain f s!"{name} takes {params.length} arguments, but {args.size} are given"
    let mut outs : Array Core.Expr := #[]
    for h : i in [0:args.size] do
      outs := outs.push (← tr ctx params[i]? args[i]!)
    expect f want ret
    if guarded && !ctx.caps.guardedCalls then
      throwErrorAt f
        s!"{name} has conditions on its parameters, so it cannot yet be called inside an action, an invariant, or a claim"
    if isRule then return .call (info ret) name outs
    return .extern (info ret) name outs
  trRecord (raw : Syntax) : M Core.Expr := do
    let env ← getEnv
    let head : Ident := ⟨raw[0]⟩
    let name := nameOf head
    if let some e := eventOf env name then
      unless ctx.caps.makes == some e.maker do
        throwErrorAt head
          s!"only {e.maker} can create {name}. Take the result of {e.maker} and pass it in"
    let some fields := recordFields env name
      | throwErrorAt head s!"undefined record type: {name}"
    expect head want (.named name)
    let mut seen : List String := []
    let mut values : Array (String × Syntax × Core.Expr) := #[]
    for fs in raw[2].getArgs do
      let fid : Ident := ⟨fs[0]⟩
      let fname := nameOf fid
      let fty := fieldTy fields fname
      if fty.isNone then complain fid s!"{name} has no field {fname}"
      if seen.contains fname then complain fid s!"duplicate field {fname}"
      let v ← tr ctx fty ⟨fs[2]⟩
      seen := fname :: seen
      values := values.push (fname, fid.raw, v)
    let missing := (fields.map (·.1)).filter (!seen.contains ·)
    unless missing.isEmpty do
      complain head s!"{name} is missing fields: {", ".intercalate missing}"
    return .record { ty := .named name, ref := raw } name values

private def tyOfName (i : Syntax) : M Ty := do
  let env ← getEnv
  match nameOf i with
  | "Int" => return .int
  | "Bool" => return .bool
  | n =>
    if (recordFields env n).isSome || (ctorsOf env n).isSome then return .named n
    throwErrorAt i s!"undefined type: {n}"

private partial def tyOf (stx : Syntax) : M Ty := do
  match atomText stx[0] with
  | "Option" => return .option (← tyOf stx[1])
  | "Set" => return .set (← tyOfName stx[1])
  | "Map" => return .map (← tyOfName stx[1]) (← tyOfName stx[2])
  | _ => tyOfName stx[0]

private partial def guardProp (ctx : Ctx) (stx : TSyntax `sx) : M Core.Prop' := withRef stx do
  match stx with
  | `(sx| ($e)) => guardProp ctx e
  | `(sx| not $a) => return .not stx (← guardProp ctx a)
  | `(sx| $a and $b) => return .and stx (← guardProp ctx a) (← guardProp ctx b)
  | `(sx| $a = $b) =>
    let a ← tr ctx none a
    let b ← tr ctx (some a.ty) b
    return .eq stx a b
  | `(sx| $a < $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    return .lt stx a b
  | _ => return .holds stx (← tr ctx (some .bool) stx)

private def readParams (caps : Caps) (binders : Syntax) :
    M (Array Core.Param × List Core.Binder) := do
  let mut locals : List Core.Binder := []
  let mut params : Array Core.Param := #[]
  for b in binders.getArgs do
    let v := nameOf b[1]
    if locals.any (·.name == v) then throwErrorAt b[1] s!"duplicate parameter name: {v}"
    checkName caps b[1] v
    let ty ← tyOf b[3]
    let bound ← newBinder caps b[1] v ty
    locals := locals ++ [bound]
    params := params.push { binder := bound, guard := none }
  let mut i := 0
  for b in binders.getArgs do
    if b[4].getNumArgs == 2 then
      let condition : TSyntax `sx := ⟨b[4][1]⟩
      let prop ← guardProp { caps, locals } condition
      params := params.modify i fun p => { p with guard := some (prop, srcText condition) }
    i := i + 1
  return (params, locals)

private def summaryOf (ref : Syntax) (opt : Syntax) : M String := do
  let some s := opt.getOptional?.bind (·.isStrLit?)
    | throwErrorAt ref "missing summary string. Write it in double quotes on the line after the header"
  return s

private def calledRules (e : Core.Expr) : List String :=
  e.subexprs.toList.filterMap fun
    | .call _ rule _ => some rule
    | _ => none

private def trRuleMatch (ctx : Ctx) (ret : Ty) (body : Syntax) : M Core.Body := withRef body do
  let env ← getEnv
  let scrutinee ← tr ctx none ⟨body[1]⟩
  let cases : List (String × Option Ty) ← match scrutinee.ty with
    | .option i => pure [("Some", some i), ("None", none)]
    | .named n => match ctorsOf env n with
      | some cs => pure cs
      | none => throwErrorAt body[1] s!"{n} cannot be matched on"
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
    if let .named n := scrutinee.ty then singleValue ctor n name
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

private def trRuleSteps (ctx : Ctx) (ret : Ty) (records : Option String) (body : Syntax) :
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
      let held := (calledRules cond).any fun n =>
        ((ruleOf env n).map (!·.constraints.isEmpty)).getD false
      if mark.isNone && !held then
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

private def trRule (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let name := declName d
  let made := eventsMadeBy env name
  let caps := Caps.rule name
  let (params, locals) ← readParams caps d[2]
  if !made.isEmpty && locals.any (fun p => p.name == "data" || p.name == "made") then
    throwErrorAt d[2] "parameters of a rule that creates an event cannot be named data or made"
  let ok ← tyOf d[4]
  let recordsName := (d[5].getArgs[2]?).bind fun r => r.getArgs[1]?
  let records ← recordsName.mapM fun i => do
    unless (eventOf env (nameOf i)).isSome do
      throwErrorAt i s!"\"records\" takes an event type: {nameOf i}"
    let r := nameOf i
    if ok == .named r || ok == .option (.named r) then
      throwErrorAt i s!"the success type and the records type are the same event: {r}"
    return r
  let failure ← if d[5].getNumArgs ≥ 2 then some <$> tyOfName d[5][1] else pure none
  let ret := match failure with
    | some e => Ty.result ok e
    | none => ok
  let summary ← summaryOf d[1] d[7]
  let ctx : Ctx := { caps, locals }
  let bodyStx := d[8]
  let (body, recorded, unrecorded) ←
    if bodyStx.getKind == ``bodySteps then trRuleSteps ctx ret records bodyStx
    else if bodyStx.getKind == ``bodyMatch then
      pure (← trRuleMatch ctx ret bodyStx, [], [])
    else
      let out ← tr ctx (some ret) ⟨bodyStx[0]⟩
      pure (Core.Body.value out (markOf bodyStx[1]), [], [])
  for f in recorded do
    if unrecorded.contains f then
      throwErrorAt d[1]
        s!"failure {f} records an event on some paths but not on others. Make all paths consistent"
  if records.isSome && recorded.isEmpty then
    throwErrorAt d[1] "no \"require\" records the event named after \"records\""
  for e in made do
    unless ok == .named e.name || ok == .option (.named e.name) || records == some e.name do
      throwErrorAt d[1]
        s!"{name} is the maker of {e.name}, but its result type does not include {e.name}"
  let constraints := (nodesOf d (·.getKind == ``saniwaMark)).toList.map (idText ·[1])
  return .rule
    { ref := d, name, params, ok, failure, records, recordedFailures := recorded.eraseDups,
      summary, mark := markOf d[6], constraints, body }

private def bindValue (bound : Core.Binder) (value : Core.Expr) : Core.Bind :=
  match value with
  | .mapGet _ map key => .letKey bound map key
  | _ => .let_ bound value

private def writable (ctx : Ctx) (ref : Syntax) (name : String) : M Ty := do
  let env ← getEnv
  let some found := lookupName env ctx ref name
    | throwErrorAt ref s!"undefined state variable: {name}"
  unless (stateTy env name).isSome do
    throwErrorAt ref s!"{name} is not a state variable, so it cannot be updated"
  return found.ty

private def claimWrite (ref : Syntax) (path : Path) (v : String) : M Path := do
  if path.written.contains v then
    throwErrorAt ref s!"{v} is updated twice on the same path. Update each state variable once per path"
  return { path with written := v :: path.written }

private partial def trStmts (ctx : Ctx) (path : Path) : List Syntax → M (Array Core.Stmt)
  | [] => return #[]
  | st :: rest => withRef st do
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
        | throwErrorAt st[1] s!"undefined name: {name}"
      let .named event := value.ty
        | throwErrorAt st[1] "\"apply\" takes the value of an event that happened"
      unless (eventOf env event).isSome do
        throwErrorAt st[1] "\"apply\" takes the value of an event that happened"
      unless handlerDeclared env event do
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
    let (cases, enum) ← match scrutinee.ty with
      | .result o (.named e) => do
        let cs ← unitCases e
        pure (("ok", some o) :: cs, some e)
      | .outcome o (.named e) r fs => do
        let cs ← unitCases e
        pure (("ok", some o) ::
          cs.map fun (c, _) => (c, if fs.contains c then some (Ty.named r) else none), some e)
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
      | throwErrorAt head s!"undefined transition: {name}"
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

private partial def trLets (ctx : Ctx) (binds : Array Core.Bind) :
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

private def usesHistory (env : Environment) (body : Array Core.Stmt) : Bool :=
  (Core.Stmt.nested body).any fun
    | .apply .. => true
    | .run _ t .. => ((transitionOf env t).map (·.usesHistory)).getD false
    | _ => false

private def trTransition (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let name := declName d
  let (params, locals) ← readParams .transitionParams d[2]
  if params.any (·.guard.isSome) then
    throwErrorAt d[2] "transition parameters cannot have conditions yet"
  if !(nodesOf d (·.getKind == ``stmtApply)).isEmpty && (historyEvents env).isEmpty then
    throwErrorAt d[1] "declare history before a transition that uses \"apply\""
  let (ctx, binds, rest) ← trLets { caps := .transition, locals } #[] d[3].getArgs.toList
  let body ← trStmts ctx {} rest
  return .transition
    { ref := d, name, params := params.map (·.binder), binds, body, hookTy := (← get).hookTy,
      hookWrites := Core.Stmt.hookWrites body, usesHistory := usesHistory env body }

private def trAction (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let attacker := d.getKind == ``saniwaAttack
  let off := if attacker then 1 else 0
  let name := declName d
  let summary ← summaryOf (nameIdent d) d[2 + off]
  let mut ctx : Ctx := { caps := .action }
  let mut binds : Array Core.Bind := #[]
  for b in d[3 + off].getArgs do
    let bname := nameOf b[1]
    if ctx.locals.any (·.name == bname) then throwErrorAt b[1] s!"duplicate name: {bname}"
    checkName ctx.caps b[1] bname
    let value ← tr ctx none ⟨b[3]⟩
    if b.getKind == ``bindLet then
      let bound ← newBinder ctx.caps b[1] bname value.ty
      ctx := ctx.bind bound
      binds := binds.push (bindValue bound value)
    else
      let .set elem := value.ty
        | throwErrorAt b[3]
            s!"\"pick\" and \"generate\" choose from a Set, but this expression is {Core.showTy value.ty}"
      let bound ← newBinder ctx.caps b[1] bname elem
      ctx := ctx.bind bound
      binds := binds.push (.pick bound value (b.getKind == ``bindGenerate))
  let body ← trStmts ctx {} d[4 + off].getArgs.toList
  if (Core.Stmt.nested body).any (· matches .also ..) then
    throwErrorAt d "\"also(...)\" is allowed only in a transition"
  let response := if attacker then none else d[5].getArgs[2]?.bind (·.isStrLit?)
  return .action
    { ref := d, name, summary, attacker, response, binds, body,
      usesHistory := usesHistory env body }

private def trInvariant (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let history := (callHeads d).any (nameOf · == "happened")
  let caps := Caps.invariant (if history then historyEvents env else [])
  let formula ← tr { caps } (some .bool) ⟨d[3]⟩
  return .invariant d (declName d) (idText d[2][1]) formula history

private partial def freeVars (env : Environment) (stx : Syntax) : List (String × Ty × Syntax) :=
  let state := stateFields env
  let bare (a : Syntax) (t : Ty) : Option (String × Ty × Syntax) :=
    if a.getNumArgs == 1 && a[0].isIdent && a[0].getId.components.length == 1 then
      let v := nameOf a[0]
      if (externOf env v).isNone && !state.any (·.1 == v) && (constantOf env (some t) v).isNone then
        some (v, t, a[0])
      else none
    else none
  let ofCall : List (String × Ty × Syntax) :=
    if stx.getNumArgs == 4 && stx[0].isIdent && atomText stx[1] == "(" then
      let n := nameOf stx[0]
      let params : List Ty := match ruleOf env n, transitionOf env n with
        | some r, _ => r.paramTys
        | _, some t => t.paramTys
        | _, _ => ((externOf env n).map (·.1)).getD []
      (stx[2].getSepArgs.toList.zip params).filterMap fun (a, t) => bare a t
    else []
  let ofMap : List (String × Ty × Syntax) :=
    if stx.getNumArgs == 4 && stx[0].isIdent && atomText stx[1] == "[" then
      match stateTy env (nameOf stx[0]) with
      | some (.map k _) => (bare stx[2] k).toList
      | _ => []
    else []
  ofCall ++ ofMap ++ stx.getArgs.toList.flatMap (freeVars env)

private partial def claimProp (ctx : Ctx) (stx : TSyntax `sx) : M Core.Prop' := withRef stx do
  match stx with
  | `(sx| ($e)) => claimProp ctx e
  | `(sx| not $a) => return .not stx (← claimProp ctx a)
  | `(sx| $a and $b) => return .and stx (← claimProp ctx a) (← claimProp ctx b)
  | `(sx| $a = $b) =>
    let a ← tr ctx none a
    let b ← tr ctx (some a.ty) b
    return .eq stx a b
  | _ =>
    let raw := stx.raw
    if raw.getNumArgs == 3 && atomText raw[1] == "is" && atomText raw[2] == "error" then
      let a ← tr ctx none ⟨raw[0]⟩
      unless (a.ty matches .result ..) do
        complain stx
          s!"\"is error\" applies to an expression that can fail, but this expression is {Core.showTy a.ty}"
      return .isError stx a
    else if raw.getNumArgs == 3 && atomText raw[1] == "is" && atomText raw[2] == "disabled" then
      disabled raw[0]
    else return .holds stx (← tr ctx (some .bool) stx)
where
  disabled (call : Syntax) : M Core.Prop' := do
    let env ← getEnv
    unless call.getNumArgs == 4 && atomText call[1] == "(" do
      throwErrorAt call "\"is disabled\" applies to a transition call"
    let name := nameOf call[0]
    let some t := transitionOf env name
      | throwErrorAt call[0] s!"undefined transition: {name}"
    let args := call[2].getSepArgs
    unless args.size == t.params.size do
      throwErrorAt call[0] s!"{name} takes {t.params.size} arguments"
    let mut values : Array Core.Expr := #[]
    for h : i in [0:args.size] do
      values := values.push (← tr ctx (t.paramTys[i]?) ⟨args[i]⟩)
    return .isDisabled stx name values

private def trClaim (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let mut found : List (String × Ty × Syntax) := []
  for (v, t, ref) in freeVars env d[3] ++ freeVars env d[5] do
    match found.find? (·.1 == v) with
    | none => found := found ++ [(v, t, ref)]
    | some (_, t', _) =>
      unless t == t' do throwErrorAt d[1] s!"{v} has different types in different places"
  let caps := Caps.claim
  let vars ← found.mapM fun (v, t, ref) => newBinder caps ref v t
  let ctx : Ctx := { caps, locals := vars }
  let premise ← claimProp ctx ⟨d[3]⟩
  let conclusion ← claimProp ctx ⟨d[5]⟩
  return .claim d (d[1].isStrLit?.getD "") (atomText d[7] == "external")
    (premise.readsState || conclusion.readsState) vars.toArray premise conclusion

private def trEvent (d : Syntax) : M Core.Decl := do
  let mut fields : List (String × Ty) := []
  for f in d[3].getSepArgs do
    let field := nameOf f[0]
    if ["data", "made", "mk", "apply", "Data"].contains field then
      throwErrorAt f[0] s!"{field} cannot be used as an event field name"
    if fields.any (·.1 == field) then throwErrorAt f[0] s!"duplicate field: {field}"
    let ty ← tyOf f[2]
    fields := fields ++ [(field, ty)]
  return .event (declName d) fields (nameOf d[6])

private def trHistory (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  unless (historyEvents env).isEmpty do throwErrorAt d "only one history declaration is allowed"
  let mut names : List String := []
  for i in d[1].getSepArgs do
    let n := nameOf i
    unless (eventOf env n).isSome do throwErrorAt i s!"history lists event types: {n}"
    names := names ++ [n]
  return .history names

private def trGroup (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let name := nameOf d[1]
  let state := (stateFields env).map (·.1)
  if state.contains name || (groupOf env name).isSome then
    throwErrorAt d[1] s!"duplicate name: {name}"
  let mut vars : List String := []
  for i in d[3].getSepArgs do
    unless state.contains (nameOf i) do throwErrorAt i s!"undefined state variable: {nameOf i}"
    vars := vars ++ [nameOf i]
  return .group name vars

private def trOn (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let event := nameOf d[1]
  unless (eventOf env event).isSome do throwErrorAt d[1] s!"\"on\" takes an event type: {event}"
  if handlerDeclared env event then
    throwErrorAt d[1] s!"duplicate state change declaration for {event}"
  let state := (stateFields env).map (·.1)
  let binder := nameOf d[3]
  checkName .handler d[3] binder
  let stmts := d[5].getArgs.toList
  let mut assigned : List String := []
  for st in stmts do
    unless [``stmtPut, ``stmtAssign, ``stmtAdd].contains st.getKind do
      throwErrorAt st "\"on\" may contain only state variable updates"
    assigned := assigned ++ [nameOf st[0]]
  let mut unchanged : List String := []
  for i in (d[6].getArgs[1]?).map (·.getSepArgs) |>.getD #[] do
    let n := nameOf i
    let vars ← match groupOf env n with
      | some vs => pure vs
      | none =>
        unless state.contains n do throwErrorAt i s!"undefined state variable or group: {n}"
        pure [n]
    for v in vars do
      if unchanged.contains v then throwErrorAt i s!"{v} appears twice in unchanged"
      if assigned.contains v then throwErrorAt i s!"{v} is both updated and listed in unchanged"
      unchanged := unchanged ++ [v]
  let missing := state.filter fun v => !assigned.contains v && !unchanged.contains v
  unless missing.isEmpty do
    throwErrorAt d[1] s!"on {event} does not say how these state variables change: {", ".intercalate missing}\nTo fix: write a statement that updates them, or list them in unchanged."
  let bound ← newBinder .handler d[3] binder (.named event)
  let body ← trStmts { caps := .handler, locals := [bound] } {} stmts
  return .on d event bound body unchanged

def decl (d : Syntax) (failedHandlers : List String := []) : CommandElabM Core.Decl :=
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
  translate.run' { failedHandlers }

end Saniwa.ToCore
