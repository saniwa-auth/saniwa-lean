import Lean.Meta.Constructions.CasesOn
import Lean.Meta.Constructions.RecOn
import Saniwa.Load
import Saniwa.Preservation.Spec
import Saniwa.Preservation.Tactic
open Lean Elab Command Meta

namespace Saniwa.Preservation

private def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

private def synchronous {α : Type} (x : TermElabM α) : CommandElabM α :=
  liftTermElabM <| withOptions
    (fun o => ((Elab.async.set o false).setBool `linter.unusedSimpArgs false).setBool
      `debug.skipKernelTC false) x

private def define (goal : Goal) : TermElabM Unit := do
  addDecl <| .defnDecl
    { name := goal.name, levelParams := [], type := mkSort Level.zero, value := goal.statement,
      hints := .abbrev, safety := .safe }
  enableRealizationsForConst goal.name

private def isCurrent (env : Environment) (goal : Goal) : Bool :=
  match env.find? goal.name with
  | some (.defnInfo d) => d.value == goal.statement
  | _ => false

private def reachableIsCurrent (env : Environment) (spec : Spec) : Bool :=
  match env.find? reachableName with
  | some (.inductInfo i) =>
    i.type == spec.reachableType && i.numParams == spec.params &&
      i.ctors == spec.ctors.map (·.name) &&
      spec.ctors.all fun c => (env.find? c.name).any (·.type == c.type)
  | _ => false

private def outdated (env : Environment) (spec : Spec) : Array Name :=
  let goals := spec.all.filterMap fun g => if isCurrent env g then none else some g.name
  if reachableIsCurrent env spec then goals else goals.push reachableName

private def regenerate : String :=
  "Run #model_obligations once, after the last declaration of the model"

elab "#model_obligations" : command => do
  let model ← currentModel
  let count ← synchronous do
    let spec ← buildSpec model
    let env ← getEnv
    let names := spec.all.map (·.name) |>.push reachableName
    if let some name := names.find? env.contains then
      throwError "{name} is already declared. {regenerate}"
    for goal in spec.all do define goal
    addDecl <| .inductDecl [] spec.params
      [{ name := reachableName, type := spec.reachableType, ctors := spec.ctors }] false
    mkCasesOn reachableName
    mkRecOn reachableName
    enableRealizationsForConst reachableName
    for ctor in spec.ctors do enableRealizationsForConst ctor.name
    return spec.all.size
  logInfo s!"generated {count} obligations and the predicate {reachableName}"

private def theorems (env : Environment) : List TheoremVal :=
  let imported := (env.header.moduleNames.zip env.header.moduleData).toList.flatMap
    fun (name, data) =>
      if [`Init, `Std, `Lean, `Lake].contains name.getRoot then [] else data.constants.toList
  (env.constants.map₂.toList.map (·.2) ++ imported).filterMap fun
    | .thmInfo t => some t
    | _ => none

inductive Status where
  | proved (by_ : Name) (axioms : Array Name)
  | sorried (by_ : Name)
  | nonStandard (by_ : Name) (axioms : Array Name)
  | missing

private def status (env : Environment) (found : List TheoremVal) (goal : Goal) :
    CommandElabM Status := do
  let current := isCurrent env goal
  let proofs := found.filterMap fun t =>
    if t.type == goal.statement || (current && t.type == .const goal.name []) then some t.name
    else none
  let checked ← (proofs.toArray.qsort Name.lt).mapM fun p => do
    return (p, ← liftCoreM (collectAxioms p))
  let extra (used : Array Name) := used.filter (!allowedAxioms.contains ·)
  if let some (p, used) := checked.find? fun (_, used) => (extra used).isEmpty then
    return .proved p used
  if let some (p, used) := checked.find? fun (_, used) => !used.contains ``sorryAx then
    return .nonStandard p (extra used)
  return (checked[0]?.map fun (p, _) => Status.sorried p).getD .missing

private def requireGenerated (spec : Spec) : CommandElabM Unit := do
  let env ← getEnv
  if spec.all.all (!env.contains ·.name) then
    throwError "the obligations are not generated. {regenerate}"
  let stale := outdated env spec
  unless stale.isEmpty do
    throwError "the model changed after #model_obligations, or other declarations use these names, so these declarations are missing or do not match the current model: {", ".intercalate (stale.toList.map toString)}. {regenerate}"

private def attempt (goal : Goal) : TermElabM Bool := withCurrHeartbeats do
  let saved ← Term.saveState
  let earlier ← Core.getMessageLog
  Core.resetMessageLog
  let proved ← tryCatchRuntimeEx
    (do
      let hole ← mkFreshExprSyntheticOpaqueMVar goal.statement
      let remaining ← Tactic.run hole.mvarId! do
        Tactic.evalTactic (← `(tactic| saniwa_preserve))
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars hole
      unless remaining.isEmpty && !(← MonadLog.hasErrors) && !proof.hasSorry &&
          !proof.hasExprMVar do
        return false
      let name := goal.name.str "proof"
      addDecl <| .thmDecl
        { name, levelParams := [], type := mkConst goal.name, value := proof }
      let added := (← getEnv).constants.find? name matches some (.thmInfo _)
      return added && (← collectAxioms name).all (allowedAxioms.contains ·))
    (fun _ => return false)
  unless proved do saved.restore
  Core.setMessageLog earlier
  return proved

elab "prove_obligations" : command => do
  let model ← currentModel
  let spec ← synchronous (buildSpec model)
  requireGenerated spec
  let found := theorems (← getEnv)
  let mut proved := 0
  let mut already := 0
  let mut failed : Array Name := #[]
  for goal in spec.all do
    if (← status (← getEnv) found goal) matches .proved .. then
      already := already + 1
    else if ← synchronous (attempt goal) then
      proved := proved + 1
    else
      failed := failed.push goal.name
  let summary := s!"proved {proved} of {spec.all.size} obligations" ++
    if already == 0 then "" else s!", {already} had a proof"
  if failed.isEmpty then logInfo summary
  else
    logInfo s!"{summary}\nnot proved:\n{"\n".intercalate (failed.toList.map (s!"  {·}"))}"

private def combine (parts : List Expr) : Expr :=
  match parts with
  | [] => mkConst ``True
  | [only] => only
  | first :: rest => mkApp2 (mkConst ``And) first (combine rest)

private def pair : List (Expr × Expr) → Expr × Expr
  | [] => (mkConst ``True, mkConst ``True.intro)
  | [only] => only
  | (p, x) :: rest =>
    let (q, y) := pair rest
    (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q x y)

private def parts : Nat → Expr → MetaM (List Expr)
  | 0, _ => return []
  | 1, whole => return [whole]
  | n + 1, whole => do
    let first ← mkAppM ``And.left #[whole]
    return first :: (← parts n (← mkAppM ``And.right #[whole]))

private def addTheorem (name : Name) (type value : Expr) : TermElabM Unit := do
  match (← getEnv).constants.find? name with
  | some (.thmInfo t) =>
    unless t.type == type do
      throwError "{name} is already declared with another statement"
  | some _ => throwError "{name} is already declared, so the theorem cannot be generated"
  | none => addDecl <| .thmDecl { name, levelParams := [], type, value }

private def conclude (model : Model) (spec : Spec) (proofs : Array (Array Name)) :
    TermElabM Unit := do
  let recursor ← getConstInfo (reachableName.str "rec")
  let count := model.invariants.size
  let (allType, allValue) ← forallBoundedTelescope spec.reachableType (some spec.params)
    fun leading body => do
      forallTelescope body fun state _ => do
        let holdsAt (state : Array Expr) : MetaM (List Expr) :=
          model.invariants.toList.mapM fun inv => do
            let fn ← applied leading (Saniwa.Env.subjectName inv.name)
            mkEq (mkAppN fn (if inv.usesHistory then state else state.take 1))
              (mkConst ``Bool.true)
        let reached := mkAppN (mkAppN (mkConst reachableName) leading) state
        withLocalDeclD `reached reached fun h => do
          let conclusion := combine (← holdsAt state)
          let motive ← withLocalDeclD `reached reached fun r =>
            mkLambdaFVars (state.push r) conclusion
          let mut type ← instantiateForall recursor.type (leading.push motive)
          let mut minors : Array Expr := #[]
          for step in [0:spec.ctors.length] do
            let .forallE _ domain rest _ := type | throwError "internal error: unexpected recursor"
            let minor ← forallTelescope domain fun xs goal => do
              let proofsOf := proofs.map (·[step]!)
              let targets ← holdsAt goal.getAppArgs.pop
              let values ← if step == 0 then
                  pure <| proofsOf.toList.map fun p => mkAppN (mkConst p) leading
                else do
                  let ih := xs.back!
                  let premises ← parts count ih
                  let fields := xs.pop
                  let binders := fields.pop.pop
                  pure <| proofsOf.toList.map fun p =>
                    mkAppN (mkConst p) (leading ++ binders ++ premises.toArray ++ #[fields.back!])
              mkLambdaFVars xs (pair (targets.zip values)).2
            minors := minors.push minor
            type := rest.instantiate1 minor
          let value := mkAppN (mkConst (reachableName.str "rec"))
            ((leading.push motive) ++ minors ++ state.push h)
          let binders := leading ++ state.push h
          return (← mkForallFVars binders conclusion, ← mkLambdaFVars binders value)
  addTheorem allName allType allValue
  forallTelescope allType fun xs conclusion => do
    let whole := mkAppN (mkConst allName) xs
    let mut rest := conclusion
    let values ← parts count whole
    for inv in model.invariants, value in values, i in [0:count] do
      let target := if i + 1 == count then rest else rest.appFn!.appArg!
      unless i + 1 == count do rest := rest.appArg!
      addTheorem (holdsName inv.name) (← mkForallFVars xs target) (← mkLambdaFVars xs value)

private def explain (goal : Goal) : Status → Option String
  | .proved .. => none
  | .sorried p => some s!"the proof uses sorry: {goal.name} ({p})"
  | .nonStandard p axioms => some s!"the proof uses non-standard axioms: {goal.name} ({p}) {axioms}"
  | .missing => some s!"an obligation has no proof: {goal.name}"

private def checkInvariants : CommandElabM Unit := do
  let model ← currentModel
  let spec ← synchronous (buildSpec model)
  let env ← getEnv
  let found := theorems env
  let mut problems : Array String := #[]
  let mut proofs : Array (Array Name) := #[]
  let mut used : Array Name := #[]
  for goals in spec.goals do
    let mut mine : Array Name := #[]
    for goal in goals do
      let result ← status env found goal
      if let some problem := explain goal result then problems := problems.push problem
      if let .proved p axioms := result then
        mine := mine.push p
        used := used ++ axioms.filter (!used.contains ·)
    proofs := proofs.push mine
  for problem in problems do logError problem
  requireGenerated spec
  unless problems.isEmpty do return
  synchronous (conclude model spec proofs)
  for inv in model.invariants do
    let extra := (← liftCoreM (collectAxioms (holdsName inv.name))).filter
      (!allowedAxioms.contains ·)
    unless extra.isEmpty do
      throwError "the invariant depends on non-standard axioms: {inv.name} {extra}"
  logInfo s!"every invariant holds in every reachable state: {", ".intercalate (model.invariants.toList.map (·.name))} ({spec.all.size} obligations, axioms: {used.qsort Name.lt})"

elab "#check_model" : command => do
  elabCommand (← `(command| #check_claims))
  checkInvariants

end Saniwa.Preservation
