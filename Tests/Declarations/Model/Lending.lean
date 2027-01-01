import Tests.Declarations.Model.Support
import Tests.Declarations.Model.Standards

load_model "../../Models/Declarations/Model/Lending.lean"

namespace Tests.Model

open Lean Elab Command Saniwa

def lending : String := model_literal%

private def stored : String := include_str "../../Models/Declarations/Model/sample.json"

#eval show IO Unit from do
  let written := lending.splitOn "\n"
  let committed := stored.splitOn "\n"
  unless written == committed do
    let line := (written.zip committed).findIdx fun (a, b) => a != b
    throw <| IO.userError s!"sample.json differs from the written model at line {line + 1}"

#guard (Ir.parse stored).toOption.map Ir.validate == some []

private def exprName : Core.Expr → String
  | .var .. => "var" | .state .. => "state" | .happened .. => "happened" | .extern .. => "extern"
  | .call .. => "call" | .bool .. => "bool" | .none .. => "none" | .some .. => "some"
  | .ctor .. => "ctor" | .record .. => "record" | .update .. => "update" | .field .. => "field"
  | .mapGet .. => "mapGet" | .mapPut .. => "mapPut" | .mapKeys .. => "mapKeys"
  | .contains .. => "contains" | .not .. => "not" | .and .. => "and" | .implies .. => "implies"
  | .eq .. => "eq" | .lt .. => "lt" | .add .. => "add" | .forAll .. => "forAll"
  | .isSome .. => "isSome" | .ite .. => "ite" | .ok .. => "ok" | .error .. => "error"
  | .raw .. => "raw" | .text .. => "text" | .const .. => "const" | .int .. => "int"
  | .le .. => "le" | .gt .. => "gt" | .ge .. => "ge" | .or .. => "or" | .forSome .. => "forSome"
  | .durationLit .. => "durationLit" | .seconds .. => "seconds" | .setLit .. => "setLit"
  | .mapLit .. => "mapLit" | .marked .. => "marked" | .isCase .. => "isCase"

private def stmtNames : Core.Stmt → List String
  | .require .. => ["require"]
  | .write _ _ _ (.assign _) => ["write", "assign"]
  | .write _ _ _ (.put ..) => ["write", "put"]
  | .write _ _ _ (.insert _ none) => ["write", "insert"]
  | .write _ _ _ (.insert _ (some _)) => ["write", "insert when"]
  | .also .. => ["also"]
  | .disabled .. => ["disabled"]
  | .apply .. => ["apply"]
  | .cases _ scrutinee arms =>
    ["cases", match scrutinee.ty with
      | .option _ => "cases of an option"
      | .named _ => "cases of a declared type"
      | .result .. =>
        if arms.any (·.1.ctor == "error") then "cases of a whole result"
        else "cases of a flat result"
      | .outcome .. => "cases of an outcome"
      | _ => "cases of another type"]
  | .run _ _ _ none => ["run"]
  | .run _ _ _ (some (binder, _)) =>
    ["run", if binder.ref.isMissing then "run without also" else "run with also"]

private def bindName : Core.Bind → String
  | .let_ .. => "let_" | .letKey .. => "letKey" | .pick _ _ false => "pick"
  | .pick _ _ true => "generate"

private def propNames : Core.Prop' → List String
  | .not _ a => "not" :: propNames a
  | .and _ a b => "and" :: propNames a ++ propNames b
  | .or _ a b => "or" :: propNames a ++ propNames b
  | .eq .. => ["eq"] | .lt .. => ["lt"] | .le .. => ["le"] | .gt .. => ["gt"] | .ge .. => ["ge"]
  | .isError .. => ["isError"] | .isDisabled .. => ["isDisabled"] | .holds .. => ["holds"]

private def declNames : Core.Decl → List String
  | .rule d =>
    ["rule"] ++ (match d.body with
      | .value .. => ["value body"]
      | .steps .. => [if d.records.isSome then "recording steps" else "steps body"]
      | .cases .. => ["cases body"]) ++
    d.params.toList.flatMap fun p => (p.guard.map fun g => propNames g.1).getD []
  | .transition d => ["transition"] ++ d.binds.toList.map bindName
  | .action d => [if d.attacker then "attacker action" else "action"] ++
      d.binds.toList.map bindName ++ (d.response.map fun _ => "response").toList
  | .invariant .. => ["invariant"]
  | .claim _ _ proved _ _ premise conclusion _ =>
    ["claim", if proved then "external claim" else "pending claim"] ++
      propNames premise ++ propNames conclusion
  | .event .. => ["event"]
  | .history .. => ["history"]
  | .group .. => ["group"]
  | .on .. => ["on"]
  | .typeDecl d => ["typeDecl", match d.shape with
      | .identifier => "identifier" | .text .. => "text" | .enum .. => "enum"
      | .union .. => "union" | .record .. => "record" | .duration => "duration"]
  | .valueDecl d => ["valueDecl", if d.choices then "choices" else "const"]
  | .state .. => ["state"]
  | .external _ => ["external"]
  | .source s => ["source", match s with
      | .actor _ => "actor" | .document _ => "document" | .requirement _ => "requirement"
      | .designDecision _ => "designDecision"]

private def constructorsOf (env : Environment) (type : Name) : List String :=
  match env.find? type with
  | some (.inductInfo info) => info.ctors.map (·.getString!)
  | _ => []

run_cmd do
  let env ← getEnv
  let decls := Env.coreDecls env
  let found :=
    (decls.flatMap fun d => d.exprs.toList.map exprName) ++
    (decls.flatMap fun d => d.stmts.toList.flatMap stmtNames) ++
    decls.flatMap declNames
  let required :=
    (constructorsOf env ``Core.Expr).filter (· != "raw") ++
    constructorsOf env ``Core.Stmt ++ constructorsOf env ``Core.Bind ++
    constructorsOf env ``Core.Decl ++ constructorsOf env ``Core.Prop' ++
    ["assign", "put", "insert", "insert when", "cases of an option", "cases of a declared type",
      "cases of a whole result", "cases of a flat result", "cases of an outcome",
      "run without also", "run with also", "generate", "value body", "steps body",
      "recording steps", "cases body", "attacker action", "response", "external claim",
      "pending claim", "identifier", "text", "enum", "union", "record", "duration", "choices",
      "const", "actor", "document", "requirement", "designDecision"]
  let missing := required.filter (!found.contains ·)
  unless missing.isEmpty do throwError "the model has no node of these kinds: {missing}"

end Tests.Model
