import Saniwa.Ir.Types

namespace Saniwa.Ir

structure Issue where
  path : String
  message : String
  deriving Inhabited, BEq

instance : ToString Issue := ⟨fun i => s!"{i.path}: {i.message}"⟩

namespace Validate

private structure State where
  issues : Array Issue := #[]
  bound : List String := []
  used : List String := []

private abbrev M := StateM State

private def report (path message : String) : M Unit :=
  modify fun s => { s with issues := s.issues.push { path, message } }

private def ensure (holds : Bool) (path message : String) : M Unit :=
  unless holds do report path message

private def each {α : Type} (path : String) (items : List α) (check : String → α → M Unit) :
    M Unit :=
  items.zipIdx.forM fun (x, i) => check s!"{path}[{i}]" x

private def unique (what : String) (entries : List (String × String)) : M Unit := do
  let mut seen : List String := []
  for (path, name) in entries do
    ensure (!seen.contains name) path s!"duplicate {what} \"{name}\""
    seen := name :: seen

private def entries {α : Type} (path key : String) (name : α → String) (items : List α) :
    List (String × String) :=
  items.zipIdx.map fun (x, i) =>
    (if key.isEmpty then s!"{path}[{i}]" else s!"{path}[{i}].{key}", name x)

private def isControl (c : Char) : Bool := c.val ≤ 0x1F || (0x7F ≤ c.val && c.val ≤ 0x9F)

private def allows : Charset → Char → Bool
  | .ascii, c => 0x20 ≤ c.val && c.val ≤ 0x7E
  | .base64url, c => c.isAlphanum || "-_".toList.contains c
  | .unreserved, c => c.isAlphanum || "-._~".toList.contains c
  | .text, c => !isControl c
  | .multilineText, c => !isControl c || "\t\n\r".toList.contains c

private def textValue (path type value : String) (charset : Option Charset)
    (length : Option LengthRange) : M Unit := do
  ensure (charset.all fun c => value.toList.all (allows c)) path
    s!"the value has a character outside the charset of \"{type}\""
  ensure (length.all fun l => l.min ≤ value.length && value.length ≤ l.max) path
    s!"the value has a length outside the range of \"{type}\""

private def decimal (digits : List Char) : Option Nat :=
  if digits.all Char.isDigit then
    some (digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

private def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 2 => if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

private def isFullDate (date : String) : Bool :=
  match date.toList with
  | [y₁, y₂, y₃, y₄, '-', m₁, m₂, '-', d₁, d₂] =>
    match decimal [y₁, y₂, y₃, y₄], decimal [m₁, m₂], decimal [d₁, d₂] with
    | some year, some month, some day =>
      1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysInMonth year month
    | _, _, _ => false
  | _ => false

private def newDeclaration : M Unit := modify fun s => { s with bound := [] }

private def bindLocal (path name : String) : M Unit := do
  ensure (!(← get).bound.contains name) path
    s!"local name \"{name}\" is bound more than once in this declaration"
  modify fun s => { s with bound := name :: s.bound }

private structure Context where
  model : Model
  scope : List String := []
  readsState : Bool := false
  readsHistory : Bool := false
  readsSettings : Bool := false
  forbidsSettings : Bool := false
  allowsDisabled : Bool := false
  uses : Option (List String) := some []
  makes : Option String := none

private def Context.with (cx : Context) (name : String) : Context :=
  { cx with scope := name :: cx.scope }

private def findType (m : Model) (name : String) : Option TypeDecl :=
  m.types.find? (·.name == name)

private def findEvent (m : Model) (name : String) : Option Event :=
  m.events.find? (·.name == name)

private def findSetting (m : Model) (name : String) : Option Setting :=
  m.settings.find? (·.name == name)

private def findTransition (m : Model) (name : String) : Option Transition :=
  m.transitions.find? (·.name == name)

private def caseNames (m : Model) (name : String) : Option (List (String × Bool)) :=
  match (findType m name).map TypeDecl.shape with
  | some (.enum cases) => some (cases.map (·, false))
  | some (.union cases) => some (cases.map fun c => (c.name, c.payload.isSome))
  | some _ => none
  | none => (findSetting m name).map fun s => s.options.map fun o => (o.name, false)

private def recordFields (m : Model) (name : String) : Option (List Param) :=
  match (findType m name).map TypeDecl.shape with
  | some (.record fields) => some fields
  | some _ => none
  | none => (findEvent m name).map (·.fields)

private def eventRef (m : Model) (path name : String) : M Unit :=
  ensure (findEvent m name).isSome path s!"unknown event \"{name}\""

private def basisRef (m : Model) (path id : String) : M Unit :=
  ensure (m.bases.any (·.id == id)) path s!"unknown basis \"{id}\""

private def optionalBasis (m : Model) (path : String) (id : Option String) : M Unit :=
  id.forM (basisRef m s!"{path}.basis")

private def requirementRef (m : Model) (path id : String) : M Unit :=
  ensure (m.requirements.any (·.id == id)) path s!"unknown requirement \"{id}\""

private def stateRef (m : Model) (path name : String) : M Unit :=
  ensure (m.state.any (·.name == name)) path s!"unknown state variable \"{name}\""

private def optionRef (m : Model) (path : String) (c : SettingChoice) : M Unit := do
  match findSetting m c.setting with
  | none => report s!"{path}.setting" s!"unknown setting \"{c.setting}\""
  | some s =>
    ensure (s.options.any (·.name == c.option)) s!"{path}.option"
      s!"setting \"{c.setting}\" has no option \"{c.option}\""

private partial def ty (m : Model) (path : String) : Ty → M Unit
  | .bool | .int => pure ()
  | .named n =>
    ensure ((findType m n).isSome || (findEvent m n).isSome || (findSetting m n).isSome)
      s!"{path}.name" s!"unknown type \"{n}\""
  | .set e => ty m s!"{path}.elem" e
  | .option i => ty m s!"{path}.inner" i
  | .result o e => do
    ty m s!"{path}.ok" o
    ty m s!"{path}.err" e
  | .map k v => do
    ty m s!"{path}.key" k
    ty m s!"{path}.value" v
  | .outcome o e recorded failures => do
    ty m s!"{path}.ok" o
    ty m s!"{path}.err" e
    eventRef m s!"{path}.recorded" recorded
    let cases := match e with
      | .named n => (caseNames m n).getD []
      | _ => []
    each s!"{path}.failures" failures fun p f =>
      ensure (cases.any (·.1 == f)) p s!"the error type has no case \"{f}\""

private def errorCases (m : Model) : Ty → Option (List (String × Bool))
  | .named n => caseNames m n
  | _ => none

private def matchCases (m : Model) (path : String) (variants : List String) :
    Ty → M (Option (List (String × Bool)))
  | .option _ => pure (some [("Some", true), ("None", false)])
  | .named n => pure (caseNames m n)
  | .result _ err => do
    let cases := errorCases m err
    let reserved := (cases.getD []).any fun c => c.1 == "ok" || c.1 == "error"
    ensure (!reserved) s!"{path}.scrutineeTy"
      "the error type of a matched result cannot have a case named \"ok\" or \"error\""
    match cases with
    | some cases =>
      if variants.contains "error" then pure (some [("ok", true), ("error", true)])
      else pure (some (("ok", true) :: cases))
    | none => pure (some [("ok", true), ("error", true)])
  | .outcome _ err _ failures => do
    let cases := errorCases m err
    ensure (!(cases.getD []).any (·.1 == "ok")) s!"{path}.scrutineeTy"
      "the error type of a matched outcome cannot have a case named \"ok\""
    pure <| cases.map fun cs =>
      ("ok", true) :: cs.map fun c => (c.1, failures.contains c.1 || c.2)
  | _ => pure none

private def branches {α : Type} (cx : Context) (path : String) (scrutineeTy : Ty)
    (items : List (Branch α)) (body : Context → String → α → M Unit) (key : String) :
    M Unit := do
  ty cx.model s!"{path}.scrutineeTy" scrutineeTy
  let cases ← matchCases cx.model path (items.map (·.variant)) scrutineeTy
  if cases.isNone then report s!"{path}.scrutineeTy" "this type cannot be matched on"
  let mut seen : List String := []
  for (b, i) in items.zipIdx do
    let at_ := s!"{path}.branches[{i}]"
    ensure (!seen.contains b.variant) s!"{at_}.variant" s!"duplicate branch \"{b.variant}\""
    seen := b.variant :: seen
    if let some cases := cases then
      match cases.lookup b.variant with
      | none => report s!"{at_}.variant" s!"the matched type has no case \"{b.variant}\""
      | some carries =>
        ensure (carries || b.binder.isNone) s!"{at_}.binder"
          s!"case \"{b.variant}\" carries no value to bind"
    let inner ← match b.binder with
      | some name =>
        bindLocal s!"{at_}.binder" name
        pure (cx.with name)
      | none => pure cx
    body inner s!"{at_}.{key}" b.body
  if let some cases := cases then
    let missing := (cases.map (·.1)).filter (!seen.contains ·)
    ensure missing.isEmpty s!"{path}.branches"
      s!"the match is not exhaustive, missing cases: {", ".intercalate missing}"

private def arity (path what name : String) (expected actual : Nat) : M Unit :=
  ensure (expected == actual) path
    s!"{what} \"{name}\" takes {expected} arguments, but {actual} are given"

private def usesCovered (cx : Context) (path name : String) (needed : List String) : M Unit := do
  modify fun s => { s with used := s.used ++ needed }
  if cx.forbidsSettings then
    for s in needed do
      report path s!"an application cannot depend on setting \"{s}\", which \"{name}\" uses"
  let some uses := cx.uses | return
  for s in needed do
    ensure (uses.contains s) path
      s!"\"{name}\" uses setting \"{s}\", which is not listed in uses here"

private def namedValues (path : String) (fields : List (Named Expr))
    (check : String → Expr → M Unit) : M Unit := do
  unique "name" (entries path "name" (·.name) fields)
  each path fields fun p f => check s!"{p}.value" f.value

private partial def expr (cx : Context) (path : String) (e : Expr) : M Unit := do
  let m := cx.model
  let go (key : String) (e : Expr) : M Unit := expr cx s!"{path}.{key}" e
  let all (key : String) (es : List Expr) : M Unit := each s!"{path}.{key}" es (expr cx)
  let type (key : String) (t : Ty) : M Unit := ty m s!"{path}.{key}" t
  let result (v : Expr) (key : String) (ok err : Ty) : M Unit := do
    go key v
    type "okTy" ok
    type "errTy" err
  match e with
  | .«local» n => ensure (cx.scope.contains n) s!"{path}.name" s!"unbound local \"{n}\""
  | .state n =>
    stateRef m s!"{path}.name" n
    ensure cx.readsState path "state cannot be read here"
  | .const n =>
    ensure (m.constants.any (·.name == n)) s!"{path}.name" s!"unknown constant \"{n}\""
  | .parameter n =>
    ensure (m.parameters.any (·.name == n)) s!"{path}.name" s!"unknown parameter \"{n}\""
  | .choices n =>
    ensure (m.choices.any (·.name == n)) s!"{path}.name" s!"unknown choices \"{n}\""
  | .setting n =>
    ensure (findSetting m n).isSome s!"{path}.name" s!"unknown setting \"{n}\""
    if cx.forbidsSettings then report path s!"an application cannot depend on setting \"{n}\""
    else ensure cx.readsSettings path "a setting can be read only by a function"
    if cx.readsSettings then
      ensure ((cx.uses.getD []).contains n) path
        s!"setting \"{n}\" is read but not listed in uses"
  | .bool _ => pure ()
  | .int v =>
    ensure (v.natAbs ≤ maxInt) s!"{path}.value" "the integer is outside the supported range"
  | .text t v =>
    match (findType m t).map TypeDecl.shape with
    | some .identifier => pure ()
    | some (.text charset length _) =>
      unless v.isEmpty do textValue s!"{path}.value" t v charset length
    | _ => report s!"{path}.type" s!"\"{t}\" is not an identifier type or a text type"
  | .duration s =>
    ensure (s ≤ maxInt) s!"{path}.seconds" "the integer is outside the supported range"
  | .none t => type "inner" t
  | .some v => go "value" v
  | .ok v o err | .err v o err => result v "value" o err
  | .outcomeOk v o err r =>
    result v "value" o err
    eventRef m s!"{path}.recordedTy" r
  | .failed v o err r =>
    result v "error" o err
    eventRef m s!"{path}.recordedTy" r
  | .recorded v event o err r =>
    result v "error" o err
    go "event" event
    eventRef m s!"{path}.recordedTy" r
  | .variant t n payload =>
    match caseNames m t with
    | none => report s!"{path}.type" s!"\"{t}\" is not a type with cases"
    | some cases =>
      match cases.lookup n with
      | none => report s!"{path}.name" s!"type \"{t}\" has no case \"{n}\""
      | some carries =>
        ensure (carries == payload.isSome) path
          (if carries then s!"case \"{n}\" needs a payload" else s!"case \"{n}\" takes no payload")
    payload.forM (go "payload")
  | .record t fields =>
    match recordFields m t with
    | none => report s!"{path}.type" s!"\"{t}\" is not a record type or an event"
    | some declared =>
      each s!"{path}.fields" fields fun p f =>
        ensure (declared.any (·.name == f.name)) s!"{p}.name" s!"\"{t}\" has no field \"{f.name}\""
      for d in declared do
        ensure (fields.any (·.name == d.name)) s!"{path}.fields" s!"missing field \"{d.name}\""
    if let some event := findEvent m t then
      ensure (cx.makes == some event.maker) path
        s!"only function \"{event.maker}\" can create event \"{t}\""
    namedValues s!"{path}.fields" fields (expr cx)
  | .«with» t target updates =>
    let declared := match (findType m t).map TypeDecl.shape with
      | some (.record fields) => some fields
      | _ => none
    match declared with
    | none => report s!"{path}.type" s!"\"{t}\" is not a record type"
    | some declared =>
      each s!"{path}.updates" updates fun p f =>
        ensure (declared.any (·.name == f.name)) s!"{p}.name" s!"\"{t}\" has no field \"{f.name}\""
    go "target" target
    namedValues s!"{path}.updates" updates (expr cx)
  | .field t target n =>
    match recordFields m t with
    | none => report s!"{path}.type" s!"\"{t}\" is not a record type or an event"
    | some declared =>
      ensure (declared.any (·.name == n)) s!"{path}.name" s!"\"{t}\" has no field \"{n}\""
    go "target" target
  | .setLit t items =>
    type "elem" t
    all "items" items
  | .mapLit k v items =>
    type "key" k
    type "value" v
    each s!"{path}.entries" items fun p x => do
      expr cx s!"{p}.key" x.key
      expr cx s!"{p}.value" x.value
  | .mapGet map key => go "map" map; go "key" key
  | .mapPut map key value => go "map" map; go "key" key; go "value" value
  | .mapKeys map => go "map" map
  | .contains s x => go "set" s; go "item" x
  | .union a b => go "left" a; go "right" b
  | .happened event =>
    eventRef m s!"{path}.event" event
    ensure cx.readsHistory path "the history can be read only by an invariant"
    ensure (m.history.contains event) s!"{path}.event" s!"event \"{event}\" is not in the history"
  | .not a => go "operand" a
  | .binary _ a b => go "left" a; go "right" b
  | .seconds v => go "value" v
  | .«if» c a b => go "cond" c; go "whenTrue" a; go "whenFalse" b
  | .quantify _ s x body =>
    go "set" s
    bindLocal s!"{path}.param" x
    expr (cx.with x) s!"{path}.body" body
  | .«match» scrutinee t items =>
    go "scrutinee" scrutinee
    branches cx path t items expr "body"
  | .call fn args =>
    match m.functions.find? (·.name == fn) with
    | none => report s!"{path}.fn" s!"unknown function \"{fn}\""
    | some f =>
      arity s!"{path}.args" "function" fn f.params.length args.length
      usesCovered cx path fn f.uses
    all "args" args
  | .external n args =>
    match m.externals.find? (·.name == n) with
    | none => report s!"{path}.name" s!"unknown external \"{n}\""
    | some x => arity s!"{path}.args" "external" n x.params.length args.length
    all "args" args
  | .marked basis body =>
    basisRef m s!"{path}.basis" basis
    go "body" body

private partial def proposition (cx : Context) (path : String) : Proposition → M Unit
  | .not a => proposition cx s!"{path}.operand" a
  | .and a b | .or a b => do
    proposition cx s!"{path}.left" a
    proposition cx s!"{path}.right" b
  | .compare _ a b => do
    expr cx s!"{path}.left" a
    expr cx s!"{path}.right" b
  | .isError v | .holds v => expr cx s!"{path}.value" v
  | .isDisabled t args => do
    ensure cx.allowsDisabled path "isDisabled can be used only in a claim"
    match findTransition cx.model t with
    | none => report s!"{path}.transition" s!"unknown transition \"{t}\""
    | some d => arity s!"{path}.args" "transition" t d.params.length args.length
    each s!"{path}.args" args (expr cx)

private inductive Place where
  | transition (additional : Option Ty)
  | action
  | additionalUpdates
  | application

private partial def stmt (cx : Context) (place : Place) (path : String) : Stmt → M Unit
  | .require c => do
    ensure (!(place matches .application)) path "an application may contain only assignments"
    expr cx s!"{path}.cond" c
  | .assign var v => do
    stateRef cx.model s!"{path}.variable" var
    expr cx s!"{path}.value" v
  | .also v => do
    ensure (place matches .transition (some _)) path
      "\"also\" is allowed only in a transition that declares additional updates"
    expr cx s!"{path}.value" v
  | .disabled =>
    ensure (!(place matches .application)) path "an application may contain only assignments"
  | .apply event v => do
    ensure (place matches .transition _) path "\"apply\" is allowed only in a transition"
    eventRef cx.model s!"{path}.event" event
    ensure (cx.model.history.contains event) s!"{path}.event"
      s!"event \"{event}\" is not in the history"
    ensure (cx.model.applications.any (·.event == event)) s!"{path}.event"
      s!"event \"{event}\" has no application"
    expr cx s!"{path}.value" v
  | .«match» scrutinee t items => do
    ensure (!(place matches .application)) path "an application may contain only assignments"
    expr cx s!"{path}.scrutinee" scrutinee
    branches cx path t items
      (fun inner p steps => each p steps (stmt inner place)) "steps"
  | .run t args additional => do
    ensure (place matches .transition _ | .action) path
      "\"run\" is allowed only in a transition or an action"
    each s!"{path}.args" args (expr cx)
    let callee := findTransition cx.model t
    match callee with
    | none => report s!"{path}.transition" s!"unknown transition \"{t}\""
    | some d =>
      arity s!"{path}.args" "transition" t d.params.length args.length
      usesCovered cx path t d.uses
      ensure (additional.isNone || d.additional.isSome) s!"{path}.additional"
        s!"transition \"{t}\" accepts no additional updates"
    if let some a := additional then
      bindLocal s!"{path}.additional.binder" a.binder
      each s!"{path}.additional.steps" a.steps
        (stmt (cx.with a.binder) .additionalUpdates)

private partial def statements (steps : List Stmt) : List Stmt :=
  steps.flatMap fun s => s :: match s with
    | .«match» _ _ items => items.flatMap fun b => statements b.body
    | .run _ _ (some a) => statements a.steps
    | _ => []

private def needsHistory (m : Model) (steps : List Stmt) : Bool :=
  (statements steps).any fun
    | .apply .. => true
    | .run t .. => (findTransition m t).any (·.usesHistory)
    | _ => false

private def params (cx : Context) (path : String) (items : List Param) : M Context :=
  items.zipIdx.foldlM (init := cx) fun cx (p, i) => do
    ty cx.model s!"{path}[{i}].ty" p.ty
    bindLocal s!"{path}[{i}].name" p.name
    return cx.with p.name

private def binds (cx : Context) (path : String) (inAction : Bool) (items : List Bind) :
    M Context :=
  items.zipIdx.foldlM (init := cx) fun cx (b, i) => do
    let at_ := s!"{path}[{i}]"
    match b with
    | .«let» _ v => expr cx s!"{at_}.value" v
    | .letKey _ map key =>
      expr cx s!"{at_}.map" map
      expr cx s!"{at_}.key" key
    | .pick _ source _ =>
      ensure inAction at_ "\"pick\" is allowed only in an action"
      expr cx s!"{at_}.from" source
    bindLocal s!"{at_}.name" b.name
    return cx.with b.name

private def closed (m : Model) (path : String) (e : Expr) : M Unit :=
  expr { model := m } path e

private def closedDeclaration (m : Model) (path : String) (e : Expr) : M Unit := do
  newDeclaration
  closed m path e

private def underChain (all : List Requirement) : Nat → Requirement → List Requirement
  | 0, r => [r]
  | fuel + 1, r =>
    r :: match r.under.bind fun id => all.find? (·.id == id) with
      | some parent => underChain all fuel parent
      | none => []

private def sources (m : Model) : M Unit := do
  unique "document" (entries "$.documents" "id" (·.id) m.documents)
  unique "actor" (entries "$.actors" "name" (·.name) m.actors)
  unique "requirement" (entries "$.requirements" "id" (·.id) m.requirements)
  unique "design decision" (entries "$.designDecisions" "id" (·.id) m.designDecisions)
  unique "basis" (entries "$.bases" "id" (·.id) m.bases)
  each "$.documents" m.documents fun path d =>
    ensure (isFullDate d.date) s!"{path}.date" s!"\"{d.date}\" is not a date in the form YYYY-MM-DD"
  each "$.requirements" m.requirements fun path r => do
    match m.documents.find? (·.id == r.document) with
    | none => report s!"{path}.document" s!"unknown document \"{r.document}\""
    | some d =>
      ensure (d.keywords.isSome || r.level == .none) s!"{path}.level"
        s!"document \"{d.id}\" declares no keywords, so the level must be \"none\""
    ensure (r.id.startsWith (r.document ++ "/")) s!"{path}.id"
      s!"the requirement ID must start with \"{r.document}/\""
    if let .actor name := r.subject then
      ensure (m.actors.any (·.name == name)) s!"{path}.subject.name" s!"unknown actor \"{name}\""
    if let some parent := r.under then
      match m.requirements.find? (·.id == parent) with
      | none => report s!"{path}.under" s!"unknown requirement \"{parent}\""
      | some p =>
        ensure (p.document == r.document) s!"{path}.under"
          s!"requirement \"{parent}\" belongs to another document"
        let above := (underChain m.requirements m.requirements.length r).drop 1
        ensure (!above.any (·.id == r.id)) s!"{path}.under" "the \"under\" chain is circular"
  each "$.designDecisions" m.designDecisions fun path d =>
    each s!"{path}.relates" d.relates fun p id => requirementRef m p id
  each "$.bases" m.bases fun path b =>
    each s!"{path}.items" b.items fun p item => match item with
      | .requirement id _ => requirementRef m s!"{p}.id" id
      | .decision id =>
        ensure (m.designDecisions.any (·.id == id)) s!"{p}.id" s!"unknown design decision \"{id}\""

private def returnsEvent (f : Function) (event : String) : Bool :=
  match f.returns with
  | .outcome ok _ recorded _ =>
    recorded == event || ok == .named event || ok == .option (.named event)
  | .result ok _ => ok == .named event || ok == .option (.named event)
  | t => t == .named event || t == .option (.named event)

private def vocabulary (m : Model) : M Unit := do
  unique "type name" <|
    entries "$.types" "name" (·.name) m.types ++ entries "$.events" "name" (·.name) m.events ++
      entries "$.settings" "name" (·.name) m.settings
  unique "external" (entries "$.externals" "name" (·.name) m.externals)
  unique "constant" (entries "$.constants" "name" (·.name) m.constants)
  unique "choices" (entries "$.choices" "name" (·.name) m.choices)
  unique "parameter" (entries "$.parameters" "name" (·.name) m.parameters)
  each "$.types" m.types fun path t => do
    match t.shape with
    | .identifier | .duration => pure ()
    | .text _ length _ =>
      ensure (length.all fun l => l.min ≤ l.max) s!"{path}.length"
        "the minimum length exceeds the maximum length"
      ensure (length.all fun l => l.min ≤ maxInt) s!"{path}.length.min"
        "the integer is outside the supported range"
      ensure (length.all fun l => l.max ≤ maxInt) s!"{path}.length.max"
        "the integer is outside the supported range"
    | .enum cases => unique "case" (entries s!"{path}.cases" "" id cases)
    | .union cases =>
      unique "case" (entries s!"{path}.cases" "name" (·.name) cases)
      each s!"{path}.cases" cases fun p c => c.payload.forM (ty m s!"{p}.payload")
    | .record fields =>
      unique "field" (entries s!"{path}.fields" "name" (·.name) fields)
      each s!"{path}.fields" fields fun p f => ty m s!"{p}.ty" f.ty
    closedDeclaration m s!"{path}.missing" t.missing
    if t.shape matches .identifier | .text .. then
      ensure (t.missing == .text t.name "") s!"{path}.missing"
        s!"the missing value of \"{t.name}\" must be the empty string of that type"
    optionalBasis m path t.basis
  each "$.externals" m.externals fun path x => do
    newDeclaration
    discard <| params { model := m } s!"{path}.params" x.params
    ty m s!"{path}.returns" x.returns
    basisRef m s!"{path}.basis" x.basis
  each "$.constants" m.constants fun path c => do
    ty m s!"{path}.ty" c.ty
    closedDeclaration m s!"{path}.value" c.value
    basisRef m s!"{path}.basis" c.basis
  each "$.choices" m.choices fun path c => do
    ty m s!"{path}.ty" c.ty
    closedDeclaration m s!"{path}.value" c.value
    optionalBasis m path c.basis
  each "$.parameters" m.parameters fun path p => do
    ty m s!"{path}.ty" p.ty
    p.sample.forM (closedDeclaration m s!"{path}.sample")
    if let some fn := p.checkedBy then
      match m.functions.find? (·.name == fn) with
      | none => report s!"{path}.checkedBy" s!"unknown function \"{fn}\""
      | some f => arity s!"{path}.checkedBy" "function" fn f.params.length 1
    optionalBasis m path p.basis

private def storage (m : Model) : M Unit := do
  unique "state variable" (entries "$.state" "name" (·.name) m.state)
  unique "group" (entries "$.groups" "name" (·.name) m.groups)
  unique "history event" (entries "$.history" "" id m.history)
  unique "application" (entries "$.applications" "event" (·.event) m.applications)
  each "$.events" m.events fun path e => do
    unique "field" (entries s!"{path}.fields" "name" (·.name) e.fields)
    each s!"{path}.fields" e.fields fun p f => ty m s!"{p}.ty" f.ty
    match m.functions.find? (·.name == e.maker) with
    | none => report s!"{path}.maker" s!"unknown function \"{e.maker}\""
    | some f =>
      ensure (returnsEvent f e.name) s!"{path}.maker"
        s!"function \"{e.maker}\" does not return event \"{e.name}\""
  each "$.state" m.state fun path v => do
    ty m s!"{path}.ty" v.ty
    closedDeclaration m s!"{path}.initial" v.initial
  each "$.groups" m.groups fun path g => do
    ensure (!m.state.any (·.name == g.name)) s!"{path}.name"
      s!"group \"{g.name}\" has the name of a state variable"
    unique "state variable" (entries s!"{path}.variables" "" id g.variables)
    each s!"{path}.variables" g.variables fun p v => stateRef m p v
  each "$.history" m.history fun path e => eventRef m path e
  each "$.applications" m.applications fun path a => do
    eventRef m s!"{path}.event" a.event
    newDeclaration
    bindLocal s!"{path}.binder" a.binder
    let cx : Context :=
      { model := m, scope := [a.binder], readsState := true, forbidsSettings := true, uses := none }
    each s!"{path}.steps" a.steps (stmt cx .application)
    let assigned := a.steps.filterMap fun
      | .assign var _ => some var
      | _ => none
    unique "unchanged variable" (entries s!"{path}.unchanged" "" id a.unchanged)
    each s!"{path}.unchanged" a.unchanged fun p v => do
      stateRef m p v
      ensure (!assigned.contains v) p s!"\"{v}\" is both assigned and listed as unchanged"
    for v in m.state do
      ensure (assigned.contains v.name || a.unchanged.contains v.name) path
        s!"the application does not say how state variable \"{v.name}\" changes"

private def behavior (m : Model) : M Unit := do
  unique "function" (entries "$.functions" "name" (·.name) m.functions)
  unique "transition" (entries "$.transitions" "name" (·.name) m.transitions)
  unique "action" (entries "$.actions" "name" (·.name) m.actions)
  let settingsExist (path : String) (uses : List String) : M Unit := do
    unique "setting" (entries s!"{path}.uses" "" id uses)
    each s!"{path}.uses" uses fun p s =>
      ensure (findSetting m s).isSome p s!"unknown setting \"{s}\""
  each "$.functions" m.functions fun path f => do
    newDeclaration
    settingsExist path f.uses
    let base : Context :=
      { model := m, readsSettings := true, uses := some f.uses, makes := some f.name }
    let cx ← f.params.zipIdx.foldlM (init := base) fun cx (p, i) => do
      ty m s!"{path}.params[{i}].ty" p.ty
      bindLocal s!"{path}.params[{i}].name" p.name
      return cx.with p.name
    each s!"{path}.params" f.params fun p x =>
      x.requires.forM fun r => proposition cx s!"{p}.requires.prop" r.prop
    ty m s!"{path}.returns" f.returns
    expr cx s!"{path}.body" f.body
    optionalBasis m path f.basis
  each "$.transitions" m.transitions fun path t => do
    newDeclaration
    settingsExist path t.uses
    let cx : Context := { model := m, readsState := true, uses := some t.uses }
    let cx ← params cx s!"{path}.params" t.params
    let cx ← binds cx s!"{path}.binds" false t.binds
    each s!"{path}.steps" t.steps (stmt cx (.transition t.additional))
    t.additional.forM (ty m s!"{path}.additional")
    ensure (t.usesHistory == needsHistory m t.steps) s!"{path}.usesHistory"
      s!"usesHistory must be {needsHistory m t.steps}"
  each "$.actions" m.actions fun path a => do
    newDeclaration
    settingsExist path a.uses
    let cx : Context := { model := m, readsState := true, uses := some a.uses }
    let cx ← binds cx s!"{path}.binds" true a.binds
    each s!"{path}.steps" a.steps (stmt cx .action)
    ensure (a.usesHistory == needsHistory m a.steps) s!"{path}.usesHistory"
      s!"usesHistory must be {needsHistory m a.steps}"

private def settings (m : Model) : M Unit :=
  each "$.settings" m.settings fun path s => do
    match m.requirements.find? (·.id == s.within) with
    | none => report s!"{path}.within" s!"unknown requirement \"{s.within}\""
    | some r =>
      let chain := underChain m.requirements m.requirements.length r
      let strength := (chain.map (·.level)).find? (· != Level.none)
      ensure (!strength.any (·.mandatory)) s!"{path}.within"
        s!"requirement \"{s.within}\" is mandatory, so it cannot be made a setting"
    unique "actor" (entries s!"{path}.affects" "" id s.affects)
    each s!"{path}.affects" s.affects fun p a =>
      ensure (m.actors.any (·.name == a)) p s!"unknown actor \"{a}\""
    ensure (s.options.length ≥ 2) s!"{path}.options" "a setting needs at least two options"
    unique "option" (entries s!"{path}.options" "name" (·.name) s.options)
    ensure (s.options.any (·.name == s.default)) s!"{path}.default"
      s!"the default \"{s.default}\" is not an option"
    each s!"{path}.options" s.options fun at_ o => do
      unique "stance of actor" (entries s!"{at_}.stances" "actor" (·.actor) o.stances)
      for a in s.affects do
        ensure (o.stances.any (·.actor == a)) s!"{at_}.stances" s!"no stance for actor \"{a}\""
      each s!"{at_}.stances" o.stances fun p stance => do
        ensure (s.affects.contains stance.actor) s!"{p}.actor"
          s!"actor \"{stance.actor}\" is not listed in affects"
        if let .shownBy name := stance.evidence then
          match m.invariants.find? (·.name == name) with
          | none => report s!"{p}.evidence.invariant" s!"unknown invariant \"{name}\""
          | some i =>
            ensure (i.when.all (· == { setting := s.name, option := o.name }))
              s!"{p}.evidence.invariant"
              s!"invariant \"{name}\" does not apply under option \"{o.name}\""

private def settingsUsed (cx : Context) (e : Expr) : List String :=
  ((expr cx "" e).run {}).2.used.eraseDups

private def properties (m : Model) : M Unit := do
  let invariantContext : Context :=
    { model := m, readsState := true, readsHistory := true, uses := none }
  unique "invariant" (entries "$.invariants" "name" (·.name) m.invariants)
  unique "claim" (entries "$.claims" "title" (·.title) m.claims)
  unique "counterexample" (entries "$.counterexamples" "name" (·.name) m.counterexamples)
  each "$.invariants" m.invariants fun path i => do
    newDeclaration
    basisRef m s!"{path}.basis" i.basis
    expr invariantContext s!"{path}.formula" i.formula
    match i.when with
    | none =>
      ensure i.failsUnder.isEmpty s!"{path}.failsUnder" "failsUnder requires \"when\""
    | some choice =>
      optionRef m s!"{path}.when" choice
      let others := ((findSetting m choice.setting).map (·.options.map (·.name))).getD []
        |>.filter (· != choice.option)
      unique "option" (entries s!"{path}.failsUnder" "option" (·.option) i.failsUnder)
      for o in others do
        ensure (i.failsUnder.any (·.option == o)) s!"{path}.failsUnder"
          s!"no counterexample for option \"{o}\""
      each s!"{path}.failsUnder" i.failsUnder fun p f => do
        ensure (others.contains f.option) s!"{p}.option"
          s!"\"{f.option}\" is not another option of setting \"{choice.setting}\""
        match m.counterexamples.find? (·.name == f.counterexample) with
        | none =>
          report s!"{p}.counterexample" s!"unknown counterexample \"{f.counterexample}\""
        | some c =>
          ensure (c.settings.contains { setting := choice.setting, option := f.option })
            s!"{p}.counterexample"
            s!"counterexample \"{f.counterexample}\" does not choose option \"{f.option}\""
          for name in settingsUsed invariantContext i.formula do
            ensure (c.settings.any (·.setting == name)) s!"{p}.counterexample"
              s!"counterexample \"{f.counterexample}\" does not choose setting \"{name}\", which the invariant uses"
  each "$.claims" m.claims fun path c => do
    newDeclaration
    let base : Context := { model := m, readsState := true, allowsDisabled := true, uses := none }
    let cx ← params base s!"{path}.variables" c.variables
    proposition cx s!"{path}.premise" c.premise
    proposition cx s!"{path}.conclusion" c.conclusion
  each "$.counterexamples" m.counterexamples fun path c => do
    newDeclaration
    unique "setting" (entries s!"{path}.settings" "setting" (·.setting) c.settings)
    each s!"{path}.settings" c.settings fun p s => optionRef m p s
    unique "state variable" (entries s!"{path}.start" "variable" (·.variable) c.start)
    each s!"{path}.start" c.start fun p a => do
      stateRef m s!"{p}.variable" a.variable
      closed m s!"{p}.value" a.value
    each s!"{path}.steps" c.steps fun p s => do
      match m.actions.find? (·.name == s.action) with
      | none => report s!"{p}.action" s!"unknown action \"{s.action}\""
      | some a =>
        for name in a.uses do
          ensure (c.settings.any (·.setting == name)) s!"{p}.action"
            s!"action \"{a.name}\" uses setting \"{name}\", which the counterexample does not choose"
        let picks := a.binds.filterMap fun
          | .pick name .. => some name
          | _ => none
        for name in picks do
          ensure (s.args.any (·.name == name)) s!"{p}.args" s!"no value for pick \"{name}\""
        each s!"{p}.args" s.args fun at_ x =>
          ensure (picks.contains x.name) s!"{at_}.name"
            s!"action \"{s.action}\" has no pick \"{x.name}\""
      namedValues s!"{p}.args" s.args (closed m)

end Validate

def validate (m : Model) : List Issue :=
  let checks : Validate.M Unit := do
    Validate.sources m
    Validate.vocabulary m
    Validate.storage m
    Validate.behavior m
    Validate.settings m
    Validate.properties m
  (checks.run {}).2.issues.toList

end Saniwa.Ir
