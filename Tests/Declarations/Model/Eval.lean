import Lean.Data.Json

namespace Tests.Model.Eval

open Lean (Json)

inductive Value where
  | bool (value : Bool)
  | int (value : Int)
  | text (value : String)
  | duration (seconds : Int)
  | record (type : String) (fields : List (String × Value))
  | variant (type name : String) (payload : Option Value)
  | option (value : Option Value)
  | result (ok : Bool) (value : Value)
  | recorded (error event : Value)
  | set (items : List Value)
  | map (valueTy : Json) (entries : List (Value × Value))
  deriving Inhabited

namespace Value

partial def key : Value → String
  | .bool b => s!"{b}"
  | .int i => s!"{i}"
  | .text s => s.quote
  | .duration s => s!"{s}s"
  | .record t fs => t ++ "{" ++ ",".intercalate (fs.map fun (n, v) => s!"{n}:{v.key}") ++ "}"
  | .variant t n p => s!"{t}.{n}({(p.map key).getD ""})"
  | .option v => (v.map fun x => s!"Some({x.key})").getD "None"
  | .result ok v => (if ok then "ok " else "error ") ++ v.key
  | .recorded e ev => s!"recorded {e.key} {ev.key}"
  | .set items => "[" ++ ",".intercalate (items.map key) ++ "]"
  | .map _ entries => "(" ++ ",".intercalate (entries.map fun (k, v) => s!"{k.key}=>{v.key}") ++ ")"

instance : BEq Value := ⟨fun a b => a.key == b.key⟩

def mkRecord (type : String) (fields : List (String × Value)) : Value :=
  .record type (fields.toArray.qsort fun a b => a.1 < b.1).toList

def mkSet (items : List Value) : Value :=
  let unique := items.foldl (init := []) fun found x =>
    if found.contains x then found else x :: found
  .set (unique.toArray.qsort fun a b => a.key < b.key).toList

def mkMap (valueTy : Json) (entries : List (Value × Value)) : Value :=
  let unique := entries.foldl (init := []) fun found e =>
    if found.any (·.1 == e.1) then found else e :: found
  .map valueTy (unique.toArray.qsort fun a b => a.1.key < b.1.key).toList

end Value

abbrev Bindings := List (String × Value)

structure Store where
  state : Bindings
  history : List (String × Value)
  written : List String := []
  deriving Inhabited

abbrev Externals := String → List Value → Option Value

structure Program where
  json : Json
  externals : Externals := fun _ _ => none

structure Context where
  state : Bindings := []
  history : List (String × Value) := []
  locals : Bindings := []

private def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
private def obj (j : Json) (k : String) : Except String Json := j.getObjVal? k
private def arr (j : Json) (k : String) : Except String (List Json) :=
  (j.getObjValAs? (Array Json) k).map (·.toList)
private def isKind (j : Json) (kind : String) : Bool := (str j "kind").toOption == some kind

def find (model : Program) (section_ name : String) (key : String := "name") :
    Except String Json := do
  match (← arr model.json section_).find? fun j => (str j key).toOption == some name with
  | some found => .ok found
  | none => .error s!"no entry {name} in {section_}"

private def asBool : Value → Except String Bool
  | .bool b => .ok b
  | v => .error s!"not a Boolean: {v.key}"

private def asInt : Value → Except String Int
  | .int i => .ok i
  | v => .error s!"not an integer: {v.key}"

private def asSet : Value → Except String (List Value)
  | .set items => .ok items
  | v => .error s!"not a set: {v.key}"

private def asMap : Value → Except String (Json × List (Value × Value))
  | .map valueTy entries => .ok (valueTy, entries)
  | v => .error s!"not a map: {v.key}"

private def asRecord : Value → Except String (String × Bindings)
  | .record t fs => .ok (t, fs)
  | v => .error s!"not a record: {v.key}"

private def lookup (what : String) (bindings : Bindings) (name : String) : Except String Value :=
  match bindings.lookup name with
  | some v => .ok v
  | none => .error s!"no {what} {name}"

private def bound (cx : Context) (name : String) (v : Value) : Except String Context :=
  if cx.locals.any (·.1 == name) then .error s!"{name} is bound twice"
  else .ok { cx with locals := (name, v) :: cx.locals }

private def errorCases (model : Program) (ty : Json) : Except String Bool := do
  unless isKind ty "named" do return false
  let declared ← find model "types" (← str ty "name")
  return !((arr declared "cases").toOption.getD []).isEmpty

mutual

partial def eval (model : Program) (cx : Context) (j : Json) : Except String Value := do
  let sub (k : String) : Except String Value := do eval model cx (← obj j k)
  let many (k : String) : Except String (List Value) := do (← arr j k).mapM (eval model cx)
  let named : Except String Bindings := do
    (← arr j "fields").mapM fun f => do return (← str f "name", ← eval model cx (← obj f "value"))
  match ← str j "kind" with
  | "local" => lookup "local" cx.locals (← str j "name")
  | "state" => lookup "state variable" cx.state (← str j "name")
  | "const" => eval model {} (← obj (← find model "constants" (← str j "name")) "value")
  | "choices" => eval model {} (← obj (← find model "choices" (← str j "name")) "value")
  | "bool" => return .bool (← j.getObjValAs? Bool "value")
  | "int" => return .int (← j.getObjValAs? Int "value")
  | "text" => return .text (← str j "value")
  | "duration" => return .duration (← j.getObjValAs? Int "seconds")
  | "none" => return .option none
  | "some" => return .option (some (← sub "value"))
  | "ok" | "outcomeOk" => return .result true (← sub "value")
  | "err" => return .result false (← sub "value")
  | "failed" => return .result false (← sub "error")
  | "recorded" => return .recorded (← sub "error") (← sub "event")
  | "variant" =>
    let payload ← (j.getObjVal? "payload").toOption.mapM (eval model cx)
    return .variant (← str j "type") (← str j "name") payload
  | "record" => return .mkRecord (← str j "type") (← named)
  | "with" =>
    let (type, fields) ← asRecord (← sub "target")
    let updated ← (← arr j "updates").foldlM (init := fields) fun fields u => do
      let name ← str u "name"
      discard <| lookup "field" fields name
      let value ← eval model cx (← obj u "value")
      return fields.map fun (n, v) => (n, if n == name then value else v)
    return .mkRecord type updated
  | "field" => lookup "field" (← asRecord (← sub "target")).2 (← str j "name")
  | "setLit" => return .mkSet (← many "items")
  | "mapLit" =>
    let entries ← (← arr j "entries").mapM fun e => do
      return (← eval model cx (← obj e "key"), ← eval model cx (← obj e "value"))
    return .mkMap (← obj j "value") entries
  | "mapGet" =>
    let (valueTy, entries) ← asMap (← sub "map")
    let key ← sub "key"
    match entries.find? (·.1 == key) with
    | some (_, v) => return v
    | none => missing model valueTy
  | "mapPut" =>
    let (valueTy, entries) ← asMap (← sub "map")
    let key ← sub "key"
    return .mkMap valueTy ((key, ← sub "value") :: entries)
  | "mapKeys" => return .mkSet ((← asMap (← sub "map")).2.map (·.1))
  | "contains" => return .bool ((← asSet (← sub "set")).contains (← sub "item"))
  | "union" => return .mkSet ((← asSet (← sub "left")) ++ (← asSet (← sub "right")))
  | "happened" => lookup "history" cx.history (← str j "event")
  | "not" => return .bool (!(← asBool (← sub "operand")))
  | "binary" =>
    let left ← sub "left"
    let right ← sub "right"
    match ← str j "op" with
    | "and" => return .bool ((← asBool left) && (← asBool right))
    | "or" => return .bool ((← asBool left) || (← asBool right))
    | "implies" => return .bool (!(← asBool left) || (← asBool right))
    | "eq" => return .bool (left == right)
    | "lt" => return .bool (decide ((← asInt left) < (← asInt right)))
    | "le" => return .bool (decide ((← asInt left) ≤ (← asInt right)))
    | "gt" => return .bool (decide ((← asInt left) > (← asInt right)))
    | "ge" => return .bool (decide ((← asInt left) ≥ (← asInt right)))
    | "add" => return .int ((← asInt left) + (← asInt right))
    | op => .error s!"unknown operator {op}"
  | "seconds" =>
    match ← sub "value" with
    | .duration s => return .int s
    | v => .error s!"not a duration: {v.key}"
  | "if" => if ← asBool (← sub "cond") then sub "whenTrue" else sub "whenFalse"
  | "quantify" =>
    let op ← str j "op"
    unless op == "forall" || op == "exists" do .error s!"unknown quantifier {op}"
    let items ← asSet (← sub "set")
    let param ← str j "param"
    let body ← obj j "body"
    let results ← items.mapM fun x => do asBool (← eval model (← bound cx param x) body)
    return .bool (if op == "forall" then results.all id else results.any id)
  | "match" =>
    let (inner, branch) ← select model cx j
    eval model inner (← obj branch "body")
  | "call" => call model (← str j "fn") (← many "args")
  | "external" => external model (← str j "name") (← many "args")
  | "marked" => sub "body"
  | kind => .error s!"unknown expression kind: {kind}"

partial def missing (model : Program) (ty : Json) : Except String Value := do
  match ← str ty "kind" with
  | "bool" => return .bool false
  | "int" => return .int 0
  | "option" => return .option none
  | "set" => return .set []
  | "map" => return .map (← obj ty "value") []
  | "named" => eval model {} (← obj (← find model "types" (← str ty "name")) "missing")
  | kind => .error s!"a type of kind {kind} has no missing value"

partial def select (model : Program) (cx : Context) (j : Json) : Except String (Context × Json) := do
  let ty ← obj j "scrutineeTy"
  let branches ← arr j "branches"
  let branchOf (name : String) : Option Json :=
    branches.find? fun b => (str b "variant").toOption == some name
  let (name, payload) ← match ← eval model cx (← obj j "scrutinee") with
    | .option (some v) => pure ("Some", some v)
    | .option none => pure ("None", none)
    | .variant _ name payload => pure (name, payload)
    | .result true v => pure ("ok", some v)
    | .result false v =>
      if isKind ty "result" &&
          ((branchOf "error").isSome || !(← errorCases model (← obj ty "err"))) then
        pure ("error", some v)
      else match v with
        | .variant _ name payload => pure (name, payload)
        | v => .error s!"not a failure case: {v.key}"
    | .recorded (.variant _ name _) event => pure (name, some event)
    | v => .error s!"cannot be matched on: {v.key}"
  let some branch := branchOf name | .error s!"no branch for {name}"
  match (str branch "binder").toOption, payload with
  | some binder, some v => return (← bound cx binder v, branch)
  | some binder, none => .error s!"{binder} is bound to a case without a value"
  | none, _ => return (cx, branch)

partial def retype (model : Program) (ty : Json) (v : Value) : Except String Value := do
  match ← str ty "kind", v with
  | "option", .option (some x) => return .option (some (← retype model (← obj ty "inner") x))
  | "set", .set items => return .mkSet (← items.mapM (retype model (← obj ty "elem")))
  | "result", .result ok x =>
    return .result ok (← retype model (← obj ty (if ok then "ok" else "err")) x)
  | "map", .map _ entries =>
    let keyTy ← obj ty "key"
    let valueTy ← obj ty "value"
    return .mkMap valueTy (← entries.mapM fun (k, x) => do
      return (← retype model keyTy k, ← retype model valueTy x))
  | "named", .record type fields =>
    let declared ← (find model "types" type <|> find model "events" type)
    let declaredFields ← arr declared "fields"
    let fields ← fields.mapM fun (n, x) => do
      let some field := declaredFields.find? fun f => (str f "name").toOption == some n
        | .error s!"{type} has no field {n}"
      return (n, ← retype model (← obj field "ty") x)
    return .mkRecord type fields
  | "named", .variant type name (some x) =>
    let cases ← arr (← find model "types" type) "cases"
    let some declared := cases.find? fun c => (str c "name").toOption == some name
      | .error s!"{type} has no case {name}"
    return .variant type name (some (← retype model (← obj declared "payload") x))
  | _, v => return v

partial def withParams (model : Program) (declared : Json) (args : List Value) :
    Except String Bindings := do
  let params ← arr declared "params"
  unless params.length == args.length do .error "wrong number of arguments"
  (params.zip args).mapM fun (p, v) => do
    return (← str p "name", ← retype model (← obj p "ty") v)

partial def external (model : Program) (name : String) (args : List Value) :
    Except String Value := do
  let declared ← find model "externals" name
  let args ← withParams model declared args
  let some result := model.externals name (args.map (·.2))
    | .error s!"no implementation of the external {name}"
  retype model (← obj declared "returns") result

partial def call (model : Program) (name : String) (args : List Value) : Except String Value := do
  let declared ← find model "functions" name
  eval model { locals := ← withParams model declared args } (← obj declared "body")

end

partial def holds (model : Program) (cx : Context) (j : Json) : Except String Bool := do
  match ← str j "kind" with
  | "not" => return !(← holds model cx (← obj j "operand"))
  | "and" => return (← holds model cx (← obj j "left")) && (← holds model cx (← obj j "right"))
  | "or" => return (← holds model cx (← obj j "left")) || (← holds model cx (← obj j "right"))
  | "holds" => asBool (← eval model cx (← obj j "value"))
  | "isError" =>
    match ← eval model cx (← obj j "value") with
    | .result ok _ => return !ok
    | .recorded .. => return true
    | v => .error s!"not a result: {v.key}"
  | "compare" =>
    let left ← eval model cx (← obj j "left")
    let right ← eval model cx (← obj j "right")
    match ← str j "op" with
    | "eq" => return left == right
    | "lt" => return decide ((← asInt left) < (← asInt right))
    | "le" => return decide ((← asInt left) ≤ (← asInt right))
    | "gt" => return decide ((← asInt left) > (← asInt right))
    | "ge" => return decide ((← asInt left) ≥ (← asInt right))
    | op => .error s!"unknown operator {op}"
  | kind => .error s!"unknown proposition kind: {kind}"

def requires (model : Program) (name : String) (args : List Value) : Except String Bool := do
  let declared ← find model "functions" name
  let cx : Context := { locals := ← withParams model declared args }
  let conditions := (← arr declared "params").filterMap fun p => (p.getObjVal? "requires").toOption
  conditions.foldlM (init := true) fun found c => do
    return (← holds model cx (← obj c "prop")) && found

abbrev Hook := Value → Store → Except String (Option Store)

private def noHook : Hook := fun _ _ => .error "\"also\" is not allowed here"

private def binds (model : Program) (cx : Context) (picks : List Value) :
    List Json → Except String (Option Context)
  | [] => do
    unless picks.isEmpty do .error "too many picked values"
    return some cx
  | bind :: rest => do
    let name ← str bind "name"
    let sub (k : String) : Except String Value := do eval model cx (← obj bind k)
    match ← str bind "kind" with
    | "let" => binds model (← bound cx name (← sub "value")) picks rest
    | "letKey" =>
      let (_, entries) ← asMap (← sub "map")
      let key ← sub "key"
      match entries.find? (·.1 == key) with
      | some (_, v) => binds model (← bound cx name v) picks rest
      | none => return none
    | "pick" =>
      let value :: picks := picks | .error s!"no value for {name}"
      if (← asSet (← sub "from")).contains value then
        binds model (← bound cx name value) picks rest
      else return none
    | kind => .error s!"unknown binding kind: {kind}"

partial def exec (model : Program) (cx : Context) (hook : Hook) (post : Store) :
    List Json → Except String (Option Store)
  | [] => return some post
  | step :: rest => do
    let sub (k : String) : Except String Value := do eval model cx (← obj step k)
    let next (post : Option Store) : Except String (Option Store) :=
      match post with
      | some post => exec model cx hook post rest
      | none => return none
    match ← str step "kind" with
    | "require" => if ← asBool (← sub "cond") then next (some post) else return none
    | "assign" =>
      let name ← str step "variable"
      discard <| lookup "state variable" post.state name
      if post.written.contains name then .error s!"{name} is assigned twice"
      let value ← sub "value"
      let state := post.state.map fun (n, v) => (n, if n == name then value else v)
      next (some { post with state, written := name :: post.written })
    | "also" => next (← hook (← sub "value") post)
    | "disabled" => return none
    | "apply" =>
      let event ← str step "event"
      let value ← sub "value"
      let application ← find model "applications" event "event"
      let inner : Context :=
        { cx with locals := [(← str application "binder", value)] }
      let some post ← exec model inner noHook post (← arr application "steps") | return none
      let history ← post.history.mapM fun (n, v) => do
        if n == event then return (n, Value.mkSet (value :: (← asSet v))) else return (n, v)
      next (some { post with history })
    | "match" =>
      let (inner, branch) ← select model cx step
      next (← exec model inner hook post (← arr branch "steps"))
    | "run" =>
      let callee ← find model "transitions" (← str step "transition")
      let args ← (← arr step "args").mapM (eval model cx)
      let start : Context := { cx with locals := ← withParams model callee args }
      let some inner ← binds model start [] (← arr callee "binds") | return none
      let additional : Hook ← match (step.getObjVal? "additional").toOption with
        | some a =>
          let binder ← str a "binder"
          let steps ← arr a "steps"
          pure fun v post => do exec model (← bound cx binder v) noHook post steps
        | none => pure fun _ post => .ok (some post)
      next (← exec model inner additional post (← arr callee "steps"))
    | kind => .error s!"unknown statement kind: {kind}"

def initial (model : Program) : Except String Store := do
  let state ← (← arr model.json "state").mapM fun v => do
    return (← str v "name", ← eval model {} (← obj v "initial"))
  let history ← (model.json.getObjValAs? (Array String) "history").map (·.toList)
  return { state, history := history.map (·, .set []) }

private def enter (model : Program) (store : Store) : Except String Store := do
  let state ← store.state.mapM fun (n, v) => do
    return (n, ← retype model (← obj (← find model "state" n) "ty") v)
  return { store with state, written := [] }

private def operate (model : Program) (declared : Json) (store : Store) (args picks : List Value) :
    Except String (Option Store) := do
  let pre ← enter model store
  let locals ← if (declared.getObjVal? "params").toOption.isSome then
      withParams model declared args else pure []
  let start : Context := { state := pre.state, history := pre.history, locals }
  let some cx ← binds model start picks (← arr declared "binds") | return none
  let keep : Hook := fun _ post => .ok (some post)
  let some post ← exec model cx keep pre (← arr declared "steps") | return none
  let usesHistory ← declared.getObjValAs? Bool "usesHistory"
  unless usesHistory || post.history.map (fun h => h.2.key) == pre.history.map (fun h => h.2.key) do
    .error "the history changed although usesHistory is false"
  return some post

def transition (model : Program) (name : String) (store : Store) (args : List Value) :
    Except String (Option Store) := do
  operate model (← find model "transitions" name) store args []

def action (model : Program) (name : String) (store : Store) (picks : List Value) :
    Except String (Option Store) := do
  operate model (← find model "actions" name) store [] picks

def invariant (model : Program) (name : String) (store : Store) : Except String Bool := do
  let pre ← enter model store
  let formula ← obj (← find model "invariants" name) "formula"
  asBool (← eval model { state := pre.state, history := pre.history } formula)

end Tests.Model.Eval
