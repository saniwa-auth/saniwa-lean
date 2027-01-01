import Lean.Data.Json

namespace Tests.Semantics

open Lean (Json)

inductive Value where
  | bool (value : Bool)
  | int (value : Int)
  | str (value : String)
  | record (type : String) (fields : List (String × Value))
  | variant (type name : String) (payload : Option Value)
  | option (value : Option Value)
  | result (ok : Bool) (value : Value)
  | set (items : List Value)
  | map (entries : List (Value × Value)) (fallback : Value)
  deriving Inhabited

namespace Value

partial def key : Value → String
  | .bool b => s!"{b}"
  | .int i => s!"{i}"
  | .str s => s.quote
  | .record t fs => t ++ "{" ++ ",".intercalate (fs.map fun (n, v) => s!"{n}:{v.key}") ++ "}"
  | .variant t n p => s!"{t}.{n}({(p.map key).getD ""})"
  | .option v => (v.map fun x => s!"Some({x.key})").getD "None"
  | .result ok v => (if ok then "ok " else "error ") ++ v.key
  | .set items => "[" ++ ",".intercalate (items.map key) ++ "]"
  | .map entries _ => "(" ++ ",".intercalate (entries.map fun (k, v) => s!"{k.key}=>{v.key}") ++ ")"

instance : BEq Value := ⟨fun a b => a.key == b.key⟩

def mkRecord (type : String) (fields : List (String × Value)) : Value :=
  .record type (fields.toArray.qsort fun a b => a.1 < b.1).toList

def mkSet (items : List Value) : Value :=
  let unique := items.foldl (init := []) fun found x =>
    if found.contains x then found else x :: found
  .set (unique.toArray.qsort fun a b => a.key < b.key).toList

def mkMap (entries : List (Value × Value)) (fallback : Value) : Value :=
  let unique := entries.foldl (init := []) fun found e =>
    if found.any (·.1 == e.1) then found else e :: found
  .map (unique.toArray.qsort fun a b => a.1.key < b.1.key).toList fallback

end Value

abbrev Bindings := List (String × Value)

abbrev Externs := String → List Value → Option Value

structure Program where
  fns : List Json := []
  actions : List Json := []
  invariants : List Json := []
  deriving Inhabited

structure Context where
  program : Program
  externs : Externs
  state : Bindings := []
  locals : Bindings := []

private def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
private def obj (j : Json) (k : String) : Except String Json := j.getObjVal? k
private def arr (j : Json) (k : String) : Except String (List Json) :=
  (j.getObjValAs? (Array Json) k).map (·.toList)

def named (items : List Json) (name : String) : Option Json :=
  items.find? fun j => (str j "name").toOption == some name

namespace Program

def ofJson (j : Json) : Except String Program := do
  return { fns := ← arr j "fns", actions := ← arr j "actions", invariants := ← arr j "invariants" }

def parse (text : String) : Program :=
  (Json.parse text >>= ofJson).toOption.getD {}

def names (items : List Json) : List String := items.filterMap fun j => (str j "name").toOption

end Program

private def asBool : Value → Except String Bool
  | .bool b => .ok b
  | v => .error s!"not a Bool: {v.key}"

private def asInt : Value → Except String Int
  | .int i => .ok i
  | v => .error s!"not an Int: {v.key}"

private def asSet : Value → Except String (List Value)
  | .set items => .ok items
  | v => .error s!"not a Set: {v.key}"

private def asMap : Value → Except String (List (Value × Value) × Value)
  | .map entries fallback => .ok (entries, fallback)
  | v => .error s!"not a Map: {v.key}"

private def asFields : Value → Except String (String × Bindings)
  | .record t fs => .ok (t, fs)
  | v => .error s!"not a record: {v.key}"

private def fieldOf (fields : Bindings) (name : String) : Except String Value :=
  match fields.lookup name with
  | some v => .ok v
  | none => .error s!"no field {name}"

private def caseOf : Value → Except String (String × Option Value)
  | .option (some v) => .ok ("Some", some v)
  | .option none => .ok ("None", none)
  | .result true v => .ok ("Ok", some v)
  | .result false v => .ok ("Err", some v)
  | .variant _ name payload => .ok (name, payload)
  | v => .error s!"cannot be matched on: {v.key}"

private def lookupName (cx : Context) (name : String) : Except String Value :=
  match cx.locals.lookup name <|> cx.state.lookup name <|> cx.externs name [] with
  | some v => .ok v
  | none => .error s!"unbound name: {name}"

mutual

partial def eval (cx : Context) (j : Json) : Except String Value := do
  let sub (k : String) : Except String Value := do eval cx (← obj j k)
  match ← str j "kind" with
  | "ref" => lookupName cx (← str j "name")
  | "bool" => return .bool (← j.getObjValAs? Bool "value")
  | "int" => return .int (← j.getObjValAs? Int "value")
  | "none" => return .option none
  | "some" => return .option (some (← sub "value"))
  | "ok" => return .result true (← sub "value")
  | "err" => return .result false (← sub "value")
  | "variant" =>
    let payload ← (j.getObjVal? "payload").toOption.mapM (eval cx)
    return .variant (← str j "type") (← str j "name") payload
  | "record" =>
    let fields ← (← arr j "fields").mapM fun f => do
      return (← str f "name", ← eval cx (← obj f "value"))
    return Value.mkRecord (← str j "type") fields
  | "with" =>
    let (type, fields) ← asFields (← sub "target")
    let updated ← (← arr j "updates").foldlM (init := fields) fun fields u => do
      let name ← str u "name"
      discard <| fieldOf fields name
      let value ← eval cx (← obj u "value")
      return fields.map fun (n, v) => (n, if n == name then value else v)
    return Value.mkRecord type updated
  | "field" =>
    let (_, fields) ← asFields (← sub "target")
    fieldOf fields (← str j "name")
  | "not" => return .bool (!(← asBool (← sub "operand")))
  | "binary" =>
    let left ← sub "left"
    let right ← sub "right"
    match ← str j "op" with
    | "eq" => return .bool (left == right)
    | "lt" => return .bool (decide ((← asInt left) < (← asInt right)))
    | "le" => return .bool (decide ((← asInt left) ≤ (← asInt right)))
    | "gt" => return .bool (decide ((← asInt left) > (← asInt right)))
    | "ge" => return .bool (decide ((← asInt left) ≥ (← asInt right)))
    | "or" => return .bool ((← asBool left) || (← asBool right))
    | "and" => return .bool ((← asBool left) && (← asBool right))
    | "implies" => return .bool (!(← asBool left) || (← asBool right))
    | "add" => return .int ((← asInt left) + (← asInt right))
    | op => .error s!"unknown operator {op}"
  | "durationSeconds" =>
    let (_, fields) ← asFields (← sub "value")
    fieldOf fields "seconds"
  | "if" => if ← asBool (← sub "cond") then sub "whenTrue" else sub "whenFalse"
  | "constraint" => sub "body"
  | "call" =>
    let args ← (← arr j "args").mapM (eval cx)
    call cx (← str j "fn") args
  | "mapGet" =>
    let (entries, fallback) ← asMap (← sub "map")
    let key ← sub "key"
    return ((entries.find? (·.1 == key)).map (·.2)).getD fallback
  | "mapPut" =>
    let (entries, fallback) ← asMap (← sub "map")
    let key ← sub "key"
    return Value.mkMap ((key, ← sub "value") :: entries) fallback
  | "mapKeys" =>
    let (entries, _) ← asMap (← sub "map")
    return Value.mkSet (entries.map (·.1))
  | "contains" => return .bool ((← asSet (← sub "set")).contains (← sub "item"))
  | "setLit" => return Value.mkSet (← (← arr j "items").mapM (eval cx))
  | "union" => return Value.mkSet ((← asSet (← sub "left")) ++ (← asSet (← sub "right")))
  | "quantify" =>
    let op ← str j "op"
    unless op == "forall" || op == "exists" do .error "unknown quantifier"
    let items ← asSet (← sub "set")
    let param ← str j "param"
    let body ← obj j "body"
    let results ← items.mapM fun x => do
      asBool (← eval { cx with locals := (param, x) :: cx.locals } body)
    return .bool (if op == "forall" then results.all id else results.any id)
  | "match" =>
    let (inner, branch) ← select cx j
    eval inner (← obj branch "body")
  | kind => .error s!"unknown expression kind: {kind}"

partial def select (cx : Context) (j : Json) : Except String (Context × Json) := do
  let (name, payload) ← caseOf (← eval cx (← obj j "scrutinee"))
  let some branch := (← arr j "branches").find? fun b => (str b "variant").toOption == some name
    | .error s!"no branch for {name}"
  match (str branch "binder").toOption, payload with
  | some binder, some v => return ({ cx with locals := (binder, v) :: cx.locals }, branch)
  | some binder, none => .error s!"{binder} is bound to a case without a value"
  | none, _ => return (cx, branch)

partial def call (cx : Context) (name : String) (args : List Value) : Except String Value := do
  match named cx.program.fns name with
  | some fn =>
    let params ← (← arr fn "params").mapM (str · "name")
    unless params.length == args.length do .error s!"wrong number of arguments: {name}"
    eval { cx with state := [], locals := params.zip args } (← obj fn "body")
  | none =>
    match cx.externs name args with
    | some v => return v
    | none => .error s!"unknown function: {name}"

end

structure Post where
  state : Bindings
  written : List String := []

partial def execSteps (cx : Context) (post : Post) : List Json → Except String (Option Post)
  | [] => return some post
  | step :: rest => do
    match ← str step "kind" with
    | "require" =>
      if ← asBool (← eval cx (← obj step "cond")) then execSteps cx post rest else return none
    | "assign" =>
      let variable_ ← str step "variable"
      unless (post.state.lookup variable_).isSome do .error s!"not a state variable: {variable_}"
      if post.written.contains variable_ then .error s!"assigned twice: {variable_}"
      let value ← eval cx (← obj step "value")
      let state := post.state.map fun (n, v) => (n, if n == variable_ then value else v)
      execSteps cx { state, written := variable_ :: post.written } rest
    | "match" =>
      let (inner, branch) ← select cx step
      match ← execSteps inner post (← arr branch "steps") with
      | some next => execSteps cx next rest
      | none => return none
    | kind => .error s!"unknown step kind: {kind}"

partial def execBinds (cx : Context) (args : List Value) :
    List Json → Except String (Option Context)
  | [] => do
    unless args.isEmpty do .error "too many picked values"
    return some cx
  | bind :: rest => do
    let name ← str bind "name"
    let bound (v : Value) : Context := { cx with locals := (name, v) :: cx.locals }
    match ← str bind "kind" with
    | "pick" =>
      let value :: args := args | .error s!"no value for {name}"
      let from_ ← asSet (← eval cx (← obj bind "from"))
      if from_.contains value then execBinds (bound value) args rest else return none
    | "let" =>
      let value ← obj bind "value"
      if (← str value "kind") == "mapGet" then
        let (entries, _) ← asMap (← eval cx (← obj value "map"))
        let key ← eval cx (← obj value "key")
        match entries.find? (·.1 == key) with
        | some (_, v) => execBinds (bound v) args rest
        | none => return none
      else execBinds (bound (← eval cx value)) args rest
    | kind => .error s!"unknown bind kind: {kind}"

namespace Program

def run (program : Program) (externs : Externs) (name : String) (state : Value)
    (args : List Value) : Except String (Option Value) := do
  let (type, fields) ← match state with
    | .record t fs => pure (t, fs)
    | v => .error s!"not a state: {v.key}"
  let cx : Context := { program, externs, state := fields }
  if let some action := named program.actions name then
    let some cx ← execBinds cx args (← arr action "binds") | return none
    let post ← execSteps cx { state := fields } (← arr action "steps")
    return post.map fun p => Value.mkRecord type p.state
  if (named program.fns name).isSome then return some (← call cx name args)
  if let some invariant := named program.invariants name then
    unless args.isEmpty do .error s!"an invariant takes no arguments: {name}"
    return some (← eval cx (← obj invariant "formula"))
  .error s!"not in the intermediate representation: {name}"

end Program

end Tests.Semantics
