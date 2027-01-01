import Saniwa.ToCore.Stmt
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

def readParams (caps : Caps) (binders : Syntax) :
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

def summaryOf (ref : Syntax) (opt : Syntax) : M String := do
  let some s := opt.getOptional?.bind (·.isStrLit?)
    | throwErrorAt ref "missing summary string. Write it in double quotes on the line after the header"
  return s

def trRule (d : Syntax) : M Core.Decl := do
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

def usesHistory (env : Environment) (body : Array Core.Stmt) : Bool :=
  (Core.Stmt.nested body).any fun
    | .apply .. => true
    | .run _ t .. => ((transitionOf env t).map (·.usesHistory)).getD false
    | _ => false

def trTransition (d : Syntax) : M Core.Decl := do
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

def trAction (d : Syntax) : M Core.Decl := do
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

def trInvariant (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let caps := Caps.invariant (historyEvents env)
  let formula ← tr { caps } (some .bool) ⟨d[3]⟩
  let history := formula.subexprs.any (· matches .happened ..)
  return .invariant d (declName d) (idText d[2][1]) formula history

partial def freeVars (env : Environment) (stx : Syntax) (bound : List String := []) :
    List (String × Ty × Syntax) :=
  if stx.getKind == ``sxForAll || stx.getKind == ``sxForSome then
    let (found, inner) := stx[2].getSepArgs.foldl (init := ([], bound)) fun (found, bound) r =>
      (found ++ freeVars env r[2] bound, nameOf r[0] :: bound)
    found ++ freeVars env stx[4] inner
  else if stx.getKind == ``sxIsSome then
    freeVars env stx[0] bound ++ freeVars env stx[7] (nameOf stx[4] :: bound)
  else
  let state := stateFields env
  let bare (a : Syntax) (t : Ty) : Option (String × Ty × Syntax) :=
    if a.getNumArgs == 1 && a[0].isIdent && a[0].getId.components.length == 1 then
      let v := nameOf a[0]
      if !bound.contains v && (externOf env v).isNone && !state.any (·.1 == v) &&
          (constantOf env (some t) v).isNone then
        some (v, t, a[0])
      else none
    else none
  let ofCall : List (String × Ty × Syntax) :=
    if stx.getNumArgs == 4 && stx[0].isIdent && atomText stx[1] == "(" then
      let n := nameOf stx[0]
      let params : List Ty := match ruleOf env n, transitionOf env n with
        | some r, _ => r.paramTys
        | _, some t => t.paramTys
        | _, _ => (((externalOf env n).map (·.paramTys)) <|> (externOf env n).map (·.1)).getD []
      (stx[2].getSepArgs.toList.zip params).filterMap fun (a, t) => bare a t
    else []
  let ofMap : List (String × Ty × Syntax) :=
    if stx.getNumArgs == 4 && stx[0].isIdent && atomText stx[1] == "[" then
      match stateTy env (nameOf stx[0]) with
      | some (.map k _) => (bare stx[2] k).toList
      | _ => []
    else []
  ofCall ++ ofMap ++ stx.getArgs.toList.flatMap (freeVars env · bound)

partial def claimProp (ctx : Ctx) (stx : TSyntax `sx) : M Core.Prop' := withRef stx do
  match stx with
  | `(sx| ($e)) => claimProp ctx e
  | `(sx| not $a) => return .not stx (← claimProp ctx a)
  | `(sx| $a and $b) => return .and stx (← claimProp ctx a) (← claimProp ctx b)
  | `(sx| $a or $b) => return .or stx (← claimProp ctx a) (← claimProp ctx b)
  | `(sx| $a = $b) =>
    let (a, b) ← trSides (tr ctx) a b
    return .eq stx a b
  | _ =>
    let raw := stx.raw
    if raw.getNumArgs == 3 && atomText raw[1] == "is" && atomText raw[2] == "error" then
      let a ← tr ctx none ⟨raw[0]⟩
      unless (a.ty matches .result .. | .outcome ..) do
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

def trClaim (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let mut found : List (String × Ty × Syntax) := []
  for (v, t, ref) in freeVars env d[3] ++ freeVars env d[5] do
    match found.find? (·.1 == v) with
    | none => found := found ++ [(v, t, ref)]
    | some (_, t', _) =>
      unless t == t' do throwErrorAt d[1] s!"{v} has different types in different places"
  for (v, _, ref) in found do requireSound ref v
  let caps := Caps.claim
  let vars ← found.mapM fun (v, t, ref) => newBinder caps ref v t
  let ctx : Ctx := { caps, locals := vars }
  let premise ← claimProp ctx ⟨d[3]⟩
  let conclusion ← claimProp ctx ⟨d[5]⟩
  return .claim d (d[1].isStrLit?.getD "") (atomText d[7] == "external")
    (premise.readsState || conclusion.readsState) vars.toArray premise conclusion

def trEvent (d : Syntax) : M Core.Decl := do
  let mut fields : List (String × Ty) := []
  for f in d[3].getSepArgs do
    let field := nameOf f[0]
    if ["data", "made", "mk", "apply", "Data"].contains field then
      throwErrorAt f[0] s!"{field} cannot be used as an event field name"
    if fields.any (·.1 == field) then throwErrorAt f[0] s!"duplicate field: {field}"
    let ty ← tyOf f[2]
    let env ← getEnv
    if let some other := (Core.namedIn ty).find? (eventOf env · |>.isSome) then
      throwErrorAt f[2] s!"an event field cannot have the type of an event: {other}"
    fields := fields ++ [(field, ty)]
  return .event (declName d) fields (nameOf d[6])

def trHistory (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  unless (historyEvents env).isEmpty do throwErrorAt d "only one history declaration is allowed"
  let mut names : List String := []
  for i in d[1].getSepArgs do
    let n := nameOf i
    unless (eventOf env n).isSome do throwErrorAt i s!"history lists event types: {n}"
    names := names ++ [n]
  return .history names

def trGroup (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let name := nameOf d[1]
  let state := (stateFields env).map (·.1)
  if state.contains name || (groupOf env name).isSome then
    throwErrorAt d[1] s!"duplicate name: {name}"
  let mut vars : List String := []
  for i in d[3].getSepArgs do
    unless state.contains (nameOf i) do throwErrorAt i s!"undefined state variable: {nameOf i}"
    if vars.contains (nameOf i) then throwErrorAt i s!"{nameOf i} appears twice in group {name}"
    vars := vars ++ [nameOf i]
  return .group name vars

def trOn (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let event := nameOf d[1]
  unless (eventOf env event).isSome do throwErrorAt d[1] s!"\"on\" takes an event type: {event}"
  if handles env event || env.contains (Name.str (subjectName event) "apply") then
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

end Saniwa.ToCore
