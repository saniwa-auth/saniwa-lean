import Saniwa.Env
import Saniwa.Load

open Lean Elab Command

namespace Tests.Semantics.Scope

private def str (j : Json) (key : String) : Option String := (j.getObjValAs? String key).toOption
private def arr (j : Json) (key : String) : Array Json :=
  (j.getObjValAs? (Array Json) key).toOption.getD #[]

private def bind (scope : List String) (name : String) : List String × List String :=
  (name :: scope, if scope.contains name then [s!"binds {name} again"] else [])

partial def scopeErrors (scope : List String) (j : Json) : List String :=
  match j with
  | .arr items => items.toList.flatMap (scopeErrors scope)
  | .obj kvs =>
    let inside (scope : List String) (skip : List String) :=
      kvs.toList.flatMap fun (k, v) => if skip.contains k then [] else scopeErrors scope v
    let under (name : Option String) (skip : List String) (node : Json) : List String :=
      let (scope, again) := match name with
        | some n => bind scope n
        | none => (scope, [])
      again ++ match node with
        | .obj fields => fields.toList.flatMap fun (k, v) =>
          if skip.contains k then [] else scopeErrors scope v
        | _ => []
    match str j "kind" with
    | some "ref" =>
      let name := (str j "name").getD ""
      if scope.contains name then [] else [s!"{name} is not bound"]
    | some "quantify" =>
      scopeErrors scope (j.getObjValD "set") ++ under (str j "param") ["set", "constraint"] j
    | some "match" =>
      scopeErrors scope (j.getObjValD "scrutinee") ++
        (arr j "branches").toList.flatMap fun b => under (str b "binder") ["constraint"] b
    | _ => inside scope ["constraint"]
  | _ => []

def actionErrors (globals : List String) (action : Json) : List String :=
  let (scope, found) := (arr action "binds").foldl (init := (globals, [])) fun (scope, found) b =>
    let found := found ++ scopeErrors scope (b.getObjValD "value") ++
      scopeErrors scope (b.getObjValD "from")
    let (scope, again) := bind scope ((str b "name").getD "")
    (scope, found ++ again)
  found ++ scopeErrors scope (.arr (arr action "steps"))

elab "#check_action_scopes" : command => do
  let env ← getEnv
  let externs := (Saniwa.Env.envConstNames env).toList.filterMap fun n =>
    if (Saniwa.Env.externOf env n.getString!).any (·.1.isEmpty) then some n.getString! else none
  let globals := (Saniwa.Env.stateFields env).map (·.1) ++ externs
  IO.FS.withTempFile fun _ path => do
    elabCommand (← `(command| #saniwa_ir $(Syntax.mkStrLit path.toString)))
    if (← get).messages.hasErrors then return
    let ir ← ofExcept (Json.parse (← IO.FS.readFile path))
    for action in arr ir "actions" do
      for problem in actionErrors globals action do
        logError s!"{(str action "name").getD ""}: {problem}"

end Tests.Semantics.Scope
