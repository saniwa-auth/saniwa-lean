import Saniwa.Env
open Lean

namespace Saniwa.ToCore

open Saniwa.Env

def externalNames (names : List String) : List String :=
  names.eraseDups.mergeSort fun a b => decide (a ≤ b)

private def tyExternals (env : Environment) (ty : Ty) : List String :=
  (Core.namedIn ty).flatMap (eventExternals env)

private def exprExternals (env : Environment) (e : Core.Expr) : List String :=
  tyExternals env e.ty ++ match e with
    | .extern _ fn _ => if (externalOf env fn).isSome then [fn] else []
    | .call _ rule _ => ((ruleOf env rule).map (·.usesExternals)).getD []
    | .happened .. => historyExternals env
    | _ => []

private def transitionExternals (env : Environment) (name : String) : List String :=
  ((transitionOf env name).map (·.usesExternals)).getD []

private def stmtExternals (env : Environment) : Core.Stmt → List String
  | .apply _ event _ => handlerExternals env event ++ eventExternals env event
  | .run _ transition .. => transitionExternals env transition
  | .require .. | .write .. | .also .. | .disabled .. | .cases .. => []

private def signatureExternals (env : Environment) : Core.Decl → List String
  | .rule r =>
    (r.paramTys ++ [r.ok] ++ r.failure.toList ++ r.records.toList.map Ty.named).flatMap
      (tyExternals env)
  | .transition t =>
    (t.paramTys ++ t.hookTy.toList).flatMap (tyExternals env) ++
      if t.usesHistory then historyExternals env else []
  | .action a => if a.usesHistory then historyExternals env else []
  | .invariant _ _ _ _ usesHistory _ => if usesHistory then historyExternals env else []
  | .claim _ _ _ _ vars premise conclusion _ =>
    vars.toList.flatMap (tyExternals env ·.ty) ++
      (premise.disabled ++ conclusion.disabled).flatMap (transitionExternals env)
  | .history events _ => events.flatMap (eventExternals env)
  | .on _ event .. => eventExternals env event
  | .event .. | .group .. | .typeDecl .. | .valueDecl .. | .state .. | .source ..
  | .external .. => []

def withExternals (env : Environment) (d : Core.Decl) : Core.Decl :=
  let names := externalNames <|
    signatureExternals env d ++ d.exprs.toList.flatMap (exprExternals env) ++
      d.stmts.toList.flatMap (stmtExternals env)
  match d with
  | .rule r => .rule { r with usesExternals := names }
  | .transition t => .transition { t with usesExternals := names }
  | .action a => .action { a with usesExternals := names }
  | .invariant ref name mark formula usesHistory _ =>
    .invariant ref name mark formula usesHistory names
  | .claim ref title external overState vars premise conclusion _ =>
    .claim ref title external overState vars premise conclusion names
  | .history events _ => .history events names
  | .on ref event binder body unchanged _ => .on ref event binder body unchanged names
  | d@(.event ..) | d@(.group ..) | d@(.typeDecl ..) | d@(.valueDecl ..) | d@(.state ..)
  | d@(.source ..) | d@(.external ..) => d

end Saniwa.ToCore
