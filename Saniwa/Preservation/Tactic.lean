import Saniwa.Obligation
import Saniwa.Lemmas
open Saniwa.Model Lean Elab Tactic Meta

namespace Saniwa.Preservation

syntax "saniwa_preserve_step " ident " [" ident,* "]" " [" ident,* "]" : tactic

macro_rules
  | `(tactic| saniwa_preserve_step $step:ident [$moves,*] [$rest,*]) => `(tactic|
    (simp only [$[$moves:ident],*] at $step:ident
     try simp only [Option.ite_none_right_eq_some] at $step:ident
     repeat' (first
       | (have := And.left $step:ident; replace $step:ident := And.right $step:ident)
       | (split at $step:ident <;> try contradiction))
     all_goals (cases Option.some.inj $step:ident)
     all_goals (try clear $step:ident)
     all_goals (try simp only [$[$rest:ident],*, Set.all_eq_true, Set.all_eq_false,
       Set.any_eq_true, Set.any_eq_false, decide_eq_true_eq, decide_eq_false_iff_not,
       Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_not] at *)
     all_goals (repeat' split at *)
     all_goals (try contradiction)
     all_goals grind))

syntax "saniwa_preserve_initial " "[" ident,* "]" : tactic

macro_rules
  | `(tactic| saniwa_preserve_initial [$defs,*]) => `(tactic|
    first
    | (simp [$[$defs:ident],*, Set.all_eq_true, Set.all_eq_false, Set.any_eq_true,
        Set.any_eq_false, Set.insert_ofList, Map.put_ofList, Map.get!, Map.lookup] <;> done)
    | decide +kernel
    | (simp only [$[$defs:ident],*, Set.all_eq_true, Set.all_eq_false, Set.any_eq_true,
        Set.any_eq_false, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.not_not]
       intros
       grind))

private def returnsState (env : Environment) (name : Name) : Bool :=
  (env.find? name).any fun info =>
    let result := info.type.getForallBody
    result.isAppOfArity ``Option 1 &&
      let value := result.appArg!
      let state := if value.isAppOfArity ``Prod 2 then value.appFn!.appArg! else value
      state.isConstOf (.str `Saniwa.Model "World")

private def isStep (type : Expr) : Bool :=
  type.isAppOfArity ``Eq 3 && type.appArg!.isAppOfArity ``Option.some 2

elab "saniwa_preserve" : tactic => do
  if let .const name _ := (← instantiateMVars (← (← getMainGoal).getType)) then
    replaceMainGoal [← (← getMainGoal).deltaTarget (· == name)]
  evalTactic (← `(tactic| intros))
  withMainContext do
    let env ← getEnv
    let goal ← instantiateMVars (← (← getMainGoal).getType)
    let mut types := [goal]
    let mut last : Option LocalDecl := none
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        types := (← instantiateMVars decl.type) :: types
        last := some decl
    let step ← match last with
      | some decl => pure (if isStep (← instantiateMVars decl.type) then some decl else none)
      | none => pure none
    let ids (names : Array Name) : Array Ident := names.map mkIdent
    match step with
    | some decl =>
      let names := Saniwa.subjectDefs env types #[]
      let moves := ids (names.filter (returnsState env))
      let rest := ids (names.filter (!returnsState env ·))
      let name := `saniwaStep
      replaceMainGoal [← (← getMainGoal).rename decl.fvarId name]
      let step := mkIdent name
      evalTactic (← `(tactic| saniwa_preserve_step $step:ident [$moves,*] [$rest,*]))
    | none =>
      let initial : Name := .str (.str `Saniwa.Model "World") "initial"
      let values := ((env.find? initial).bind (·.value?)).toList
      let names := ids ((Saniwa.subjectDefs env (values ++ types) #[]).push initial)
      evalTactic (← `(tactic| saniwa_preserve_initial [$names,*]))

end Saniwa.Preservation
