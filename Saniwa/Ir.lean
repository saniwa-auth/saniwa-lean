import Saniwa.Core
open Lean

namespace Saniwa.Ir

private def node (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("kind", Json.str kind) :: fields)

private def jref (name : String) : Json := node "ref" [("name", name)]
private def jbool (value : Bool) : Json := node "bool" [("value", value)]
private def jint (value : Nat) : Json := node "int" [("value", value)]
private def jnot (a : Json) : Json := node "not" [("operand", a)]
private def jbinary (op : String) (l r : Json) : Json :=
  node "binary" [("op", op), ("left", l), ("right", r)]
private def jif (c a b : Json) : Json :=
  node "if" [("cond", c), ("whenTrue", a), ("whenFalse", b)]
private def jcall (fn : String) (args : Array Json) : Json :=
  node "call" [("fn", fn), ("args", Json.arr args)]
private def jvariant (type name : String) (payload : Option Json) : Json :=
  node "variant" <|
    [("type", Json.str type), ("name", Json.str name)] ++ (payload.map (("payload", ·))).toList
private def jmapKeys (map : Json) : Json := node "mapKeys" [("map", map)]
private def jmapGet (map key : Json) : Json := node "mapGet" [("map", map), ("key", key)]
private def jmapPut (map key value : Json) : Json :=
  node "mapPut" [("map", map), ("key", key), ("value", value)]
private def jcontains (set item : Json) : Json := node "contains" [("set", set), ("item", item)]
private def jresult (kind : String) (value : Json) (ok err : Ty) : Json :=
  node kind [("value", value), ("okTy", Core.tyJson ok), ("errTy", Core.tyJson err)]
private def jnamed (name : String) (value : Json) : Json :=
  Json.mkObj [("name", name), ("value", value)]
private def jrequire (cond : Json) : Json := node "require" [("cond", cond)]
private def jassign (var : String) (value : Json) : Json :=
  node "assign" [("variable", var), ("value", value)]
private def jlet (name : String) (value : Json) : Json :=
  node "let" [("name", name), ("value", value)]
private def jmatch (scrutinee : Json) (ty : Ty) (branches : Array Json) : Json :=
  node "match"
    [("scrutinee", scrutinee), ("scrutineeTy", Core.tyJson ty), ("branches", Json.arr branches)]

private def reference (id : String) : Json := Json.mkObj [("$ref", id)]

private def withMark (mark : Option String) (body : Json) : Json :=
  match mark with
  | some id => node "constraint" [("constraint", reference id), ("body", body)]
  | none => body

private def isMapGet (j : Json) : Bool := (j.getObjValAs? String "kind").toOption == some "mapGet"

private structure Scope where
  names : List String := []
  values : List (Nat × Json) := []
  deriving Inhabited

private def fresh (taken : List String) (name : String) : String :=
  if taken.contains name then
    let candidates := (List.range (taken.length + 1)).map fun n => s!"{name}_{n + 2}"
    (candidates.find? (!taken.contains ·)).getD name
  else name

private def Scope.bind (reserved : List String) (s : Scope) (b : Core.Binder) : String × Scope :=
  let name := fresh (reserved ++ s.names) b.name
  (name, { names := name :: s.names, values := (b.id, jref name) :: s.values })

private def Scope.alias (s : Scope) (b : Core.Binder) (value : Json) : Scope :=
  { s with values := (b.id, value) :: s.values }

private partial def expr (reserved : List String) (s : Scope) (e : Core.Expr) : Json :=
  let go := expr reserved s
  match e with
  | .var _ b => (s.values.lookup b.id).getD (jref b.name)
  | .state _ name => jref name
  | .happened _ event => jcall "happened" #[jref event]
  | .extern i fn args => if i.ref.isIdent then jref fn else jcall fn (args.map go)
  | .call _ rule args => jcall rule (args.map go)
  | .bool _ value => jbool value
  | .none i =>
    let inner := match i.ty with
      | .option t => t
      | t => t
    node "none" [("inner", Core.tyJson inner)]
  | .some _ value => node "some" [("value", go value), ("inner", Core.tyJson value.ty)]
  | .ctor _ type name payload => jvariant type name (payload.map go)
  | .record _ type fields =>
    node "record"
      [("type", type), ("fields", Json.arr (fields.map fun (name, _, value) => jnamed name (go value)))]
  | .update _ target field _ value =>
    node "with" [("target", go target), ("updates", Json.arr #[jnamed field (go value)])]
  | .field _ target name => node "field" [("target", go target), ("name", name)]
  | .mapGet _ map key => jmapGet (go map) (go key)
  | .mapPut _ map key value => jmapPut (go map) (go key) (go value)
  | .mapKeys _ map => jmapKeys (go map)
  | .contains _ set item => jcontains (go set) (go item)
  | .not _ a => jnot (go a)
  | .and _ a b => jbinary "and" (go a) (go b)
  | .implies _ a b => jbinary "implies" (go a) (go b)
  | .eq _ a b => jbinary "eq" (go a) (go b)
  | .lt _ a b => jbinary "lt" (go a) (go b)
  | .add _ a b duration =>
    jbinary "add" (go a) (if duration then node "durationSeconds" [("value", go b)] else go b)
  | .forAll _ b set body =>
    let (name, inner) := s.bind reserved b
    node "quantify"
      [("op", "forall"), ("set", go set), ("param", name), ("body", expr reserved inner body)]
  | .isSome _ scrutinee b body =>
    let (name, inner) := s.bind reserved b
    jmatch (go scrutinee) scrutinee.ty #[
      Json.mkObj [("variant", "Some"), ("binder", name), ("body", expr reserved inner body)],
      Json.mkObj [("variant", "None"), ("body", jbool false)]]
  | .ite _ cond mark a b => jif (withMark mark (go cond)) (go a) (go b)
  | .ok i value => result "ok" i.ty (go value)
  | .error i failure => result "err" i.ty (go failure)
  | .raw _ name target => (target.map go).getD (jref name)
  | .text .. | .const .. => Json.null
  | .int _ value => jint value
  | .le _ a b => jbinary "le" (go a) (go b)
  | .gt _ a b => jbinary "gt" (go a) (go b)
  | .ge _ a b => jbinary "ge" (go a) (go b)
  | .or _ a b => jbinary "or" (go a) (go b)
  | .forSome _ b set body =>
    let (name, inner) := s.bind reserved b
    node "quantify"
      [("op", "exists"), ("set", go set), ("param", name), ("body", expr reserved inner body)]
  | .durationLit _ value =>
    node "record" [("type", "Duration"), ("fields", Json.arr #[jnamed "seconds" (jint value)])]
  | .seconds _ value => node "durationSeconds" [("value", go value)]
  | .setLit i items =>
    let elem := match i.ty with
      | .set e => e
      | t => t
    node "setLit" [("elem", Core.tyJson elem), ("items", Json.arr (items.map go))]
  | .mapLit .. => Json.null
  | .marked _ mark body => withMark (some mark) (go body)
  | .isCase _ scrutinee ctor cases b body =>
    let (name, inner) := s.bind reserved b
    jmatch (go scrutinee) scrutinee.ty <| cases.toArray.map fun c =>
      if c == ctor then
        Json.mkObj [("variant", c), ("binder", name), ("body", expr reserved inner body)]
      else Json.mkObj [("variant", c), ("body", jbool false)]
where
  result (kind : String) (ty : Ty) (value : Json) : Json :=
    match ty with
    | .result ok err => jresult kind value ok err
    | .outcome ok err .. => jresult kind value ok err
    | t => jresult kind value t t

private def externs (d : Core.Decl) : List String :=
  d.exprs.toList.filterMap fun
    | .extern i fn _ => if i.ref.isIdent then some fn else none
    | _ => none

private structure Ctx where
  find : String → Option Core.TransitionDecl
  reserved : List String

private structure Lowered where
  binds : Array Json := #[]
  steps : Array Json := #[]
  deriving Inhabited

private def Lowered.append (a b : Lowered) : Lowered :=
  { binds := a.binds ++ b.binds, steps := a.steps ++ b.steps }

private def bind (ctx : Ctx) (top : Bool) (acc : Lowered × Scope) (b : Core.Bind) :
    Lowered × Scope :=
  let (out, s) := acc
  let go := expr ctx.reserved s
  let emit (x : Core.Binder) (entry : String → Json) : Lowered × Scope :=
    let (name, inner) := s.bind ctx.reserved x
    ({ out with binds := out.binds.push (entry name) }, inner)
  match b with
  | .let_ x value =>
    let value := go value
    if top && !isMapGet value then emit x (jlet · value)
    else (out, s.alias x value)
  | .letKey x map key =>
    let map := go map
    let key := go key
    if top then emit x (jlet · (jmapGet map key))
    else
      ({ out with steps := out.steps.push (jrequire (jcontains (jmapKeys map) key)) },
        s.alias x (jmapGet map key))
  | .pick x source generated =>
    let source := go source
    emit x fun name => node "pick" <|
      [("name", Json.str name), ("from", source)] ++
        (if generated then [("origin", Json.str "generated")] else [])

private def written (reserved : List String) (s : Scope) (var : String) (ty : Ty) :
    Core.Update → Json
  | .assign value => expr reserved s value
  | .put key value => jmapPut (jref var) (expr reserved s key) (expr reserved s value)
  | .insert item cond =>
    let elem := match ty with
      | .set e => e
      | _ => item.ty
    let union := node "union" [("left", jref var), ("right",
      node "setLit" [("elem", Core.tyJson elem), ("items", Json.arr #[expr reserved s item])])]
    match cond with
    | some c => jif (expr reserved s c) union (jref var)
    | none => union

mutual

private partial def block (ctx : Ctx) (top : Bool) (hook : Json → Scope → Array Json) (s : Scope)
    (body : Array Core.Stmt) : Lowered :=
  body.foldl (init := {}) fun out st => out.append (stmt ctx top hook s st)

private partial def stmt (ctx : Ctx) (top : Bool) (hook : Json → Scope → Array Json) (s : Scope) :
    Core.Stmt → Lowered
  | .require _ cond => { steps := #[jrequire (expr ctx.reserved s cond)] }
  | .write _ var ty update => { steps := #[jassign var (written ctx.reserved s var ty update)] }
  | .also _ arg => { steps := hook (expr ctx.reserved s arg) s }
  | .disabled _ => { steps := #[jrequire (jbool false)] }
  | .apply .. => {}
  | .cases _ scrutinee arms => { steps := #[cases ctx hook s scrutinee arms] }
  | .run _ transition args extra =>
    match ctx.find transition with
    | none => {}
    | some t =>
      let params := t.params.toList.zip (args.toList.map (expr ctx.reserved s))
      let callee : Scope := { names := s.names, values := params.map fun (p, v) => (p.id, v) }
      let filled (arg : Json) (site : Scope) : Array Json :=
        match extra with
        | none => #[]
        | some (x, body) =>
          let inner : Scope := { names := site.names, values := (x.id, arg) :: s.values }
          (block ctx false hook inner body).steps
      let (lets, inner) := t.binds.foldl (bind ctx top) ({}, callee)
      lets.append (block ctx top filled inner t.body)

private partial def cases (ctx : Ctx) (hook : Json → Scope → Array Json) (s : Scope)
    (scrutinee : Core.Expr) (arms : Array (Core.Pattern × Array Core.Stmt)) : Json :=
  let value := expr ctx.reserved s scrutinee
  let branch (s : Scope) (variant : String) (binder : Option Core.Binder)
      (body : Array Core.Stmt) : Json :=
    let (bound, inner) := match binder with
      | some b =>
        let (name, inner) := s.bind ctx.reserved b
        ([("binder", Json.str name)], inner)
      | none => ([], s)
    Json.mkObj <| [("variant", Json.str variant)] ++ bound ++
      [("steps", Json.arr (block ctx false hook inner body).steps)]
  match scrutinee.ty with
  | .result _ err =>
    let isOk (arm : Core.Pattern × Array Core.Stmt) : Bool := arm.1.ctor == "ok"
    let oks := (arms.filter isOk).map fun (p, body) => branch s "Ok" p.binder body
    let errs := arms.filter (!isOk ·)
    if errs.any (·.1.ctor == "error") then
      jmatch value scrutinee.ty <| oks ++ errs.map fun (p, body) => branch s "Err" p.binder body
    else
      let failure := fresh (ctx.reserved ++ s.names) "failure"
      let failed := { s with names := failure :: s.names }
      let inner := errs.map fun (p, body) => branch failed p.ctor p.binder body
      jmatch value scrutinee.ty <| oks.push <| Json.mkObj
        [("variant", "Err"), ("binder", failure),
          ("steps", Json.arr #[jmatch (jref failure) err inner])]
  | ty => jmatch value ty (arms.map fun (p, body) => branch s p.ctor p.binder body)

end

private def ruleBody (reserved : List String) (s : Scope) (d : Core.RuleDecl) : Json :=
  match d.body with
  | .value e mark => withMark mark (expr reserved s e)
  | .steps checks result =>
    let err := d.failure.getD d.ok
    checks.foldr (init := jresult "ok" (expr reserved s result) d.ok err) fun c rest =>
      let failed := jresult "err" (expr reserved s c.failure) d.ok err
      match c.cond, c.negated && c.mark.isNone with
      | .not _ a, true => jif (expr reserved s a) failed rest
      | cond, _ => jif (withMark c.mark (expr reserved s cond)) rest failed
  | .cases _ scrutinee arms =>
    let boolean := d.returns == .bool
    let branch (s : Scope) (variant : String) (arm : Core.ValueArm) : Json :=
      let (bound, inner) := match arm.pattern.binder with
        | some b =>
          let (name, inner) := s.bind reserved b
          ([("binder", Json.str name)], inner)
        | none => ([], s)
      let body := expr reserved inner arm.body
      Json.mkObj <| [("variant", Json.str variant)] ++ bound ++
        [("body", if boolean then withMark arm.mark body else body)] ++
        (if boolean then [] else (arm.mark.map fun id => ("constraint", reference id)).toList)
    let value := expr reserved s scrutinee
    let matched := jmatch value scrutinee.ty
    match scrutinee.ty with
    | .result _ err =>
      let isOk (arm : Core.ValueArm) : Bool := arm.pattern.ctor == "ok"
      let oks := (arms.filter isOk).map (branch s "Ok")
      let errs := arms.filter (!isOk ·)
      if errs.any (·.pattern.ctor == "error") then matched (oks ++ errs.map (branch s "Err"))
      else
        let failure := fresh (reserved ++ s.names) "failure"
        let failed := { s with names := failure :: s.names }
        matched <| oks.push <| Json.mkObj
          [("variant", "Err"), ("binder", failure),
            ("body", jmatch (jref failure) err
              (errs.map fun arm => branch failed arm.pattern.ctor arm))]
    | _ => matched (arms.map fun arm => branch s arm.pattern.ctor arm)

private def rule (d : Core.RuleDecl) : Json :=
  let reserved := externs (.rule d)
  let (params, s) := d.params.foldl (init := (#[], ({} : Scope))) fun (params, s) p =>
    let (name, inner) := s.bind reserved p.binder
    (params.push (Json.mkObj [("name", name), ("ty", Core.tyJson p.binder.ty)]), inner)
  Json.mkObj
    [("name", d.name), ("summary", d.summary), ("params", Json.arr params),
      ("returns", Core.tyJson d.returns), ("body", withMark d.mark (ruleBody reserved s d))]

private partial def reached (find : String → Option Core.TransitionDecl)
    (body : Array Core.Stmt) : Array Core.TransitionDecl :=
  (Core.Stmt.runs body).toArray.flatMap fun name =>
    match find name with
    | some t => #[t] ++ reached find t.body
    | none => #[]

private def action (find : String → Option Core.TransitionDecl) (stateVars : List String)
    (d : Core.ActionDecl) : Json :=
  let decls := #[Core.Decl.action d] ++ (reached find d.body).map .transition
  let ctx : Ctx := { find, reserved := stateVars ++ decls.toList.flatMap externs }
  let (lets, s) := d.binds.foldl (bind ctx true) ({}, {})
  let out := lets.append (block ctx true (fun _ _ => #[]) s d.body)
  Json.mkObj <|
    [("name", Json.str d.name), ("summary", Json.str d.summary), ("binds", Json.arr out.binds),
      ("steps", Json.arr out.steps)] ++
    (d.response.map fun r =>
      ("response", node "withoutResponse" [("reason", r)])).toList ++
    (if d.attacker then [("attacker", Json.bool true)] else [])

private def invariant (stateVars : List String) (name mark : String) (formula : Core.Expr)
    (d : Core.Decl) : Json :=
  Json.mkObj
    [("name", name), ("constraint", reference mark),
      ("formula", expr (stateVars ++ externs d) {} formula)]

private def usesMapLit (d : Core.Decl) : Bool := d.exprs.any (· matches .mapLit ..)

private def usesDeclaredValue (d : Core.Decl) : Bool :=
  d.exprs.any (· matches .text .. | .const ..)

def omitted (decls : List Core.Decl) : List String :=
  decls.filterMap fun
    | .typeDecl t => some t.name
    | .valueDecl v => some v.name
    | .state .. => some "state"
    | .external d => some d.name
    | _ => none

private def expressibleRule (events guarded : List String) (d : Core.RuleDecl) : Bool :=
  let decl := Core.Decl.rule d
  let types := d.paramTys ++ [d.ok] ++ d.failure.toList ++ decl.exprs.toList.map (·.ty)
  !d.guarded && d.records.isNone && !usesDeclaredValue decl &&
    !decl.calls.any guarded.contains && !usesMapLit decl &&
    !types.any fun t => (Core.namedIn t).any events.contains

private def expressibleStmt (find : String → Option Core.TransitionDecl) : Core.Stmt → Bool
  | .apply .. => false
  | .cases _ scrutinee _ => !(scrutinee.ty matches .outcome ..)
  | .run _ transition .. => (find transition).isSome
  | .require .. | .write .. | .also .. | .disabled .. => true

private def expressibleAction (find : String → Option Core.TransitionDecl)
    (d : Core.ActionDecl) : Bool :=
  let run := reached find d.body
  let bodies := #[d.body] ++ run.map (·.body)
  let decls := #[Core.Decl.action d] ++ run.map Core.Decl.transition
  !d.usesHistory && !decls.any (fun d => usesDeclaredValue d || usesMapLit d) &&
    bodies.all fun body => (Core.Stmt.nested body).all (expressibleStmt find)

def lower (stateVars : List String) (decls : Array Core.Decl) : Except (List String) Json :=
  let find (name : String) : Option Core.TransitionDecl := decls.findSome? fun
    | .transition t => if t.name == name then some t else none
    | _ => none
  let events := decls.toList.filterMap fun
    | .event name .. => some name
    | _ => none
  let guarded := decls.toList.filterMap fun
    | .rule d => if d.guarded then some d.name else none
    | _ => none
  let rejected := decls.toList.filterMap fun
    | .rule d => if expressibleRule events guarded d then none else some d.name
    | .action d => if expressibleAction find d then none else some d.name
    | .invariant _ name _ formula usesHistory _ =>
      if usesHistory ||
          formula.subexprs.any (fun e => e matches .happened .. | .mapLit .. | .text .. | .const ..)
      then some name else none
    | .source s => some s.label
    | _ => none
  if rejected.isEmpty then
    .ok <| Json.mkObj
      [("fns", Json.arr <| decls.filterMap fun
          | .rule d => some (rule d)
          | _ => none),
        ("actions", Json.arr <| decls.filterMap fun
          | .action d => some (action find stateVars d)
          | _ => none),
        ("invariants", Json.arr <| decls.filterMap fun
          | d@(.invariant _ name mark formula _ _) => some (invariant stateVars name mark formula d)
          | _ => none)]
  else .error rejected

end Saniwa.Ir
