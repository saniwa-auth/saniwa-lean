import Lean
open Lean Elab Term Meta

register_option saniwa.obligation : String := {
  defValue := "default"
  descr := "tactic that discharges the conditions of refined parameters (default, assumption, decide, omega, simp_all, grind)"
}

namespace Saniwa

initialize declaredValueExt : TagDeclarationExtension ← mkTagDeclarationExtension

def isSubjectDef (env : Environment) (n : Name) : Bool :=
  (`Subject).isPrefixOf n && (env.find? n matches some (.defnInfo _)) &&
    (n.getPrefix == `Subject || !n.isInternalDetail) &&
    !Meta.isMatcherCore env n && !Meta.isInstanceCore env n && !env.isProjectionFn n

partial def subjectDefs (env : Environment) (todo : List Expr) (found : Array Name) : Array Name :=
  match todo with
  | [] => found
  | e :: rest =>
    let new := e.getUsedConstants.filter fun n =>
      (isSubjectDef env n || declaredValueExt.isTagged env n) && !found.contains n
    let bodies := new.toList.filterMap fun n => (env.find? n).bind (·.value?)
    subjectDefs env (bodies ++ rest) (found ++ new)

syntax (name := obligation) "saniwa_obligation% " str : term

@[term_elab obligation] def elabObligation : TermElab := fun stx expected => do
  tryPostponeIfNoneOrMVar expected
  let some goal := expected | throwError "internal error: missing condition type"
  let goal ← instantiateMVars goal
  let message := stx[1].isStrLit?.getD ""
  let mut types := [goal]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do types := (← instantiateMVars decl.type) :: types
  let ids : Array Ident := (subjectDefs (← getEnv) types #[]).map mkIdent
  let tactic ← match saniwa.obligation.get (← getOptions) with
    | "assumption" => `(tactic| assumption)
    | "decide" => `(tactic| decide)
    | "omega" => `(tactic| omega)
    | "simp_all" => `(tactic| simp_all [$[$ids:ident],*])
    | "grind" => `(tactic| grind [$[$ids:ident],*])
    | _ => `(tactic| first
        | assumption
        | (simp_all [$[$ids:ident],*] <;> done)
        | grind [$[$ids:ident],*])
  let saved ← saveState
  let earlier ← Core.getMessageLog
  Core.resetMessageLog
  let proof ← tryCatchRuntimeEx
    (do
      let hole ← mkFreshExprSyntheticOpaqueMVar goal
      let remaining ← Tactic.run hole.mvarId! (Tactic.evalTactic tactic)
      synthesizeSyntheticMVarsNoPostponing
      if remaining.isEmpty && !(← MonadLog.hasErrors) then return some (← instantiateMVars hole)
      else return none)
    (fun _ => return none)
  match proof with
  | some p =>
    Core.setMessageLog (earlier ++ (← Core.getMessageLog))
    return p
  | none =>
    saved.restore
    Core.setMessageLog earlier
    throwError message

end Saniwa
