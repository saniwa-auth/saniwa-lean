import Saniwa.Syntax
open Lean Elab Command Meta

namespace Saniwa.Preservation

open Saniwa.Env

structure Invariant where
  name : String
  usesHistory : Bool

structure Model where
  invariants : Array Invariant
  actions : Array Core.ActionDecl
  externals : List String
  history : Option (List String)

private def reservedSteps : List String :=
  ["initial", "rec", "recOn", "casesOn", "ctorIdx", "ctorElim", "ctorElimType", "noConfusion",
    "noConfusionType", "below", "brecOn"]

private def requireComplete : CommandElabM Unit := do
  let waiting := (← getLocal).queue.waiting
  unless waiting.isEmpty do
    throwError "the model is not complete, because these declarations are still waiting: {", ".intercalate (waiting.filterMap (·.shape.label?))}"
  let failed := (← getLocal).failed
  unless failed.isEmpty do
    throwError "the model is not complete, because these declarations have errors: {", ".intercalate failed.reverse}"
  if let message :: _ := Env.clashes (← getEnv) then
    throwError "the model is not complete, because of a {message}"

def currentModel : CommandElabM Model := do
  requireComplete
  let env ← getEnv
  unless hasStateBlock env do
    throwError "the model has no state block, so it has no initial state. Declare the state with \"state\" and give every variable an initial value"
  let mut invariants : Array Invariant := #[]
  let mut actions : Array Core.ActionDecl := #[]
  let mut externals : List String := []
  for d in coreDecls env do
    match d with
    | .invariant _ name _ _ usesHistory used =>
      invariants := invariants.push ⟨name, usesHistory⟩
      externals := externals ++ used
    | .action a =>
      actions := actions.push a
      externals := externals ++ a.usesExternals
    | _ => pure ()
  if invariants.isEmpty then
    throwError "the model declares no invariant, so there is nothing to prove"
  if actions.isEmpty then
    throwError "the model declares no action, so no step could break an invariant. Declare an action"
  if let some a := actions.find? (reservedSteps.contains ·.name) then
    throwError "the action {a.name} cannot be used, because the generated Reachable predicate uses this name. Rename the action"
  let history :=
    if actions.any (·.usesHistory) || invariants.any (·.usesHistory) then some (historyEvents env)
    else none
  if history.isSome then externals := externals ++ historyExternals env
  return {
    invariants := invariants.qsort fun a b => a.name < b.name
    actions := actions.qsort fun a b => a.name < b.name
    externals := ToCore.externalNames externals
    history }

def obligationName (invariant step : String) : Name := .str (.str `Obligation invariant) step

def reachableName : Name := `Reachable

def allName : Name := .str `Obligation "all invariants"

def holdsName (invariant : String) : Name := .str `Invariant invariant

structure Goal where
  name : Name
  statement : Expr
  deriving Inhabited

private def withLeading {α : Type} [Inhabited α] (externals : List String)
    (k : Array Expr → TermElabM α) : TermElabM α := do
  let decls := externals.toArray.mapIdx fun i name =>
    (Name.mkSimple s!"external{i + 1}", BinderInfo.instImplicit,
      fun (_ : Array Expr) => (pure (mkConst (externalClass name)) : TermElabM Expr))
  withLocalDecls decls k

def applied (leading : Array Expr) (name : Name) : MetaM Expr := do
  let info ← getConstInfo name
  let mut term := mkConst name
  let mut type := info.type
  repeat
    let .forallE _ domain body binder := type | break
    unless binder.isInstImplicit do break
    let some found ← leading.findM? fun x => return (← inferType x) == domain
      | throwError "internal error: {name} needs an unknown parameter of type {domain}"
    term := mkApp term found
    type := body.instantiate1 found
  return term

private def worldTy : Expr := mkConst (modelName "World")

private def initialState (m : Model) (leading : Array Expr) : MetaM (Array Expr) := do
  let world := mkConst ((modelName "World").str "initial")
  let some events := m.history | return #[world]
  let mut history ← applied leading ((subjectName "History").str "mk")
  for _ in events do
    let .forallE _ domain _ _ ← whnf (← inferType history)
      | throwError "internal error: unexpected history structure"
    let element := domain.appArg!
    let empty := mkApp2 (mkConst ``Saniwa.Model.Set.ofList) element
      (mkApp (mkConst ``List.nil [Level.zero]) element)
    history := mkApp history empty
  return #[world, history]

private def holds (leading : Array Expr) (inv : Invariant) (state : Array Expr) : MetaM Expr := do
  let fn ← applied leading (subjectName inv.name)
  let args := if inv.usesHistory then state else state.take 1
  mkEq (mkAppN fn args) (mkConst ``Bool.true)

structure Transition where
  binders : Array Expr
  pre : Array Expr
  post : Array Expr
  step : Expr

private def withTransition {α : Type} [Inhabited α] (m : Model) (leading : Array Expr)
    (a : Core.ActionDecl) (k : Transition → TermElabM α) : TermElabM α := do
  let fn ← applied leading (subjectName a.name)
  let picks := (a.binds.filter fun b => b matches .pick ..).size
  forallBoundedTelescope (← inferType fn) (some picks) fun args _ => do
    let historyTy ← m.history.mapM fun _ => applied leading (subjectName "History")
    let declare (world history : Name) (recorded : Bool) {β : Type} (k : Array Expr → TermElabM β) :
        TermElabM β :=
      withLocalDeclD world worldTy fun s =>
        match historyTy, recorded with
        | some ty, true => withLocalDeclD history ty fun h => k #[s, h]
        | _, _ => k #[s]
    declare `s `history true fun pre =>
      declare `s' `history' a.usesHistory fun changed => do
        let post := changed ++ pre.extract changed.size pre.size
        let input := if a.usesHistory then pre else pre.take 1
        let output ← if a.usesHistory then mkAppM ``Prod.mk changed else pure changed[0]!
        let step ← mkEq (mkAppN fn (args ++ input)) (← mkAppM ``Option.some #[output])
        k { binders := args ++ pre ++ changed, pre, post, step }

private def arrows (premises : Array Expr) (conclusion : Expr) : TermElabM Expr :=
  premises.foldrM (init := conclusion) fun p rest => liftM (mkArrow p rest)

structure Spec where
  goals : Array (Array Goal)
  reachableType : Expr
  ctors : List Constructor
  params : Nat
  deriving Inhabited

def Spec.all (s : Spec) : Array Goal := s.goals.flatMap id

def buildSpec (m : Model) : TermElabM Spec := withLeading m.externals fun leading => do
  let start ← initialState m leading
  let mut goals : Array (Array Goal) := #[]
  for inv in m.invariants do
    let first ← mkForallFVars leading (← holds leading inv start)
    let mut mine : Array Goal := #[⟨obligationName inv.name "initial", first⟩]
    for a in m.actions do
      let statement ← withTransition m leading a fun t => do
        let premises ← m.invariants.mapM (holds leading · t.pre)
        let body ← arrows (premises.push t.step) (← holds leading inv t.post)
        mkForallFVars (leading ++ t.binders) body
      mine := mine.push ⟨obligationName inv.name a.name, statement⟩
    goals := goals.push mine
  let stateTys ← match m.history with
    | some _ => pure #[worldTy, ← applied leading (subjectName "History")]
    | none => pure #[worldTy]
  let reachableType ← mkForallFVars leading <|
    (#[`s, `history].zip stateTys).foldr (init := mkSort Level.zero) fun (name, ty) body =>
      mkForall name .default ty body
  let self := mkAppN (mkConst reachableName) leading
  let mut ctors : List Constructor :=
    [⟨reachableName.str "initial", ← mkForallFVars leading (mkAppN self start)⟩]
  for a in m.actions do
    let type ← withTransition m leading a fun t => do
      let body ← arrows #[mkAppN self t.pre, t.step] (mkAppN self t.post)
      mkForallFVars (leading ++ t.binders) body
    ctors := ctors ++ [⟨reachableName.str a.name, type⟩]
  return { goals, reachableType, ctors, params := leading.size }

end Saniwa.Preservation
