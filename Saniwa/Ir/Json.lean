import Lean.Data.Json
import Saniwa.Ir.Types

namespace Saniwa.Ir

open Lean (Json)

def BinOp.all : List BinOp := [.and, .or, .implies, .eq, .lt, .le, .gt, .ge, .add]

def BinOp.name : BinOp → String
  | .and => "and"
  | .or => "or"
  | .implies => "implies"
  | .eq => "eq"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"
  | .add => "add"

def Quantifier.all : List Quantifier := [.«forall», .«exists»]

def Quantifier.name : Quantifier → String
  | .«forall» => "forall"
  | .«exists» => "exists"

def Cmp.all : List Cmp := [.eq, .lt, .le, .gt, .ge]

def Cmp.name : Cmp → String
  | .eq => "eq"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def DocumentStatus.all : List DocumentStatus := [.standard, .draft]

def DocumentStatus.name : DocumentStatus → String
  | .standard => "standard"
  | .draft => "draft"

def Level.all : List Level :=
  [.must, .mustNot, .required, .shall, .shallNot, .should, .shouldNot, .recommended,
    .notRecommended, .may, .optional, .none]

def Level.name : Level → String
  | .must => "MUST"
  | .mustNot => "MUST NOT"
  | .required => "REQUIRED"
  | .shall => "SHALL"
  | .shallNot => "SHALL NOT"
  | .should => "SHOULD"
  | .shouldNot => "SHOULD NOT"
  | .recommended => "RECOMMENDED"
  | .notRecommended => "NOT RECOMMENDED"
  | .may => "MAY"
  | .optional => "OPTIONAL"
  | .none => "none"

def Charset.all : List Charset := [.ascii, .base64url, .unreserved, .text, .multilineText]

def Charset.name : Charset → String
  | .ascii => "ascii"
  | .base64url => "base64url"
  | .unreserved => "unreserved"
  | .text => "text"
  | .multilineText => "multilineText"

def ClaimProof.all : List ClaimProof := [.pending, .external]

def ClaimProof.name : ClaimProof → String
  | .pending => "pending"
  | .external => "external"

namespace Encode

private def kinded (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("kind", Json.str kind) :: fields)

private def list {α : Type} (f : α → Json) (items : List α) : Json := .arr (items.map f).toArray

private def strings (items : List String) : Json := list Json.str items

private def optional {α : Type} (key : String) (f : α → Json) : Option α → List (String × Json)
  | .none => []
  | .some v => [(key, f v)]

private def branch {α : Type} (key : String) (f : α → Json) (b : Branch α) : Json :=
  Json.mkObj <|
    [("variant", Json.str b.variant)] ++ optional "binder" Json.str b.binder ++ [(key, f b.body)]

partial def ty : Ty → Json
  | .bool => kinded "bool" []
  | .int => kinded "int" []
  | .named n => kinded "named" [("name", n)]
  | .set e => kinded "set" [("elem", ty e)]
  | .option i => kinded "option" [("inner", ty i)]
  | .result o e => kinded "result" [("ok", ty o), ("err", ty e)]
  | .map k v => kinded "map" [("key", ty k), ("value", ty v)]
  | .outcome o e r fs =>
    kinded "outcome" [("ok", ty o), ("err", ty e), ("recorded", r), ("failures", strings fs)]

mutual

partial def named (n : Named Expr) : Json :=
  Json.mkObj [("name", n.name), ("value", expr n.value)]

partial def entry (e : MapEntry Expr) : Json :=
  Json.mkObj [("key", expr e.key), ("value", expr e.value)]

partial def expr : Expr → Json
  | .«local» n => kinded "local" [("name", n)]
  | .state n => kinded "state" [("name", n)]
  | .const n => kinded "const" [("name", n)]
  | .parameter n => kinded "parameter" [("name", n)]
  | .choices n => kinded "choices" [("name", n)]
  | .setting n => kinded "setting" [("name", n)]
  | .bool v => kinded "bool" [("value", Json.bool v)]
  | .int v => kinded "int" [("value", Json.num v)]
  | .text t v => kinded "text" [("type", t), ("value", v)]
  | .duration s => kinded "duration" [("seconds", Json.num s)]
  | .none t => kinded "none" [("inner", ty t)]
  | .some v => kinded "some" [("value", expr v)]
  | .ok v o e => kinded "ok" [("value", expr v), ("okTy", ty o), ("errTy", ty e)]
  | .err v o e => kinded "err" [("value", expr v), ("okTy", ty o), ("errTy", ty e)]
  | .outcomeOk v o e r =>
    kinded "outcomeOk" [("value", expr v), ("okTy", ty o), ("errTy", ty e), ("recordedTy", r)]
  | .failed v o e r =>
    kinded "failed" [("error", expr v), ("okTy", ty o), ("errTy", ty e), ("recordedTy", r)]
  | .recorded v ev o e r =>
    kinded "recorded"
      [("error", expr v), ("event", expr ev), ("okTy", ty o), ("errTy", ty e), ("recordedTy", r)]
  | .variant t n p => kinded "variant" <| [("type", Json.str t), ("name", Json.str n)] ++
      optional "payload" expr p
  | .record t fs => kinded "record" [("type", t), ("fields", list named fs)]
  | .«with» t target us =>
    kinded "with" [("type", t), ("target", expr target), ("updates", list named us)]
  | .field t target n => kinded "field" [("type", t), ("target", expr target), ("name", n)]
  | .setLit t items => kinded "setLit" [("elem", ty t), ("items", list expr items)]
  | .mapLit k v entries =>
    kinded "mapLit" [("key", ty k), ("value", ty v), ("entries", list entry entries)]
  | .mapGet m k => kinded "mapGet" [("map", expr m), ("key", expr k)]
  | .mapPut m k v => kinded "mapPut" [("map", expr m), ("key", expr k), ("value", expr v)]
  | .mapKeys m => kinded "mapKeys" [("map", expr m)]
  | .contains s x => kinded "contains" [("set", expr s), ("item", expr x)]
  | .union a b => kinded "union" [("left", expr a), ("right", expr b)]
  | .happened e => kinded "happened" [("event", e)]
  | .not a => kinded "not" [("operand", expr a)]
  | .binary op a b => kinded "binary" [("op", op.name), ("left", expr a), ("right", expr b)]
  | .seconds v => kinded "seconds" [("value", expr v)]
  | .«if» c a b => kinded "if" [("cond", expr c), ("whenTrue", expr a), ("whenFalse", expr b)]
  | .quantify op s x body =>
    kinded "quantify" [("op", op.name), ("set", expr s), ("param", x), ("body", expr body)]
  | .«match» s t bs =>
    kinded "match"
      [("scrutinee", expr s), ("scrutineeTy", ty t), ("branches", list (branch "body" expr) bs)]
  | .call fn args => kinded "call" [("fn", fn), ("args", list expr args)]
  | .external n args => kinded "external" [("name", n), ("args", list expr args)]
  | .marked basis body => kinded "marked" [("basis", basis), ("body", expr body)]

end

partial def proposition : Proposition → Json
  | .not a => kinded "not" [("operand", proposition a)]
  | .and a b => kinded "and" [("left", proposition a), ("right", proposition b)]
  | .or a b => kinded "or" [("left", proposition a), ("right", proposition b)]
  | .compare op a b => kinded "compare" [("op", op.name), ("left", expr a), ("right", expr b)]
  | .isError v => kinded "isError" [("value", expr v)]
  | .isDisabled t args => kinded "isDisabled" [("transition", t), ("args", list expr args)]
  | .holds v => kinded "holds" [("value", expr v)]

partial def stmt : Stmt → Json
  | .require c => kinded "require" [("cond", expr c)]
  | .assign var v => kinded "assign" [("variable", var), ("value", expr v)]
  | .also v => kinded "also" [("value", expr v)]
  | .disabled => kinded "disabled" []
  | .apply e v => kinded "apply" [("event", e), ("value", expr v)]
  | .«match» s t bs =>
    kinded "match"
      [("scrutinee", expr s), ("scrutineeTy", ty t),
        ("branches", list (branch "steps" (list stmt)) bs)]
  | .run t args additional =>
    kinded "run" <| [("transition", Json.str t), ("args", list expr args)] ++
      optional "additional"
        (fun a => Json.mkObj [("binder", a.binder), ("steps", list stmt a.steps)]) additional

def bind : Bind → Json
  | .«let» n v => kinded "let" [("name", n), ("value", expr v)]
  | .letKey n m k => kinded "letKey" [("name", n), ("map", expr m), ("key", expr k)]
  | .pick n s g => kinded "pick" [("name", n), ("from", expr s), ("generated", Json.bool g)]

def document (d : Document) : Json :=
  Json.mkObj <|
    [("id", Json.str d.id), ("title", d.title), ("version", d.version), ("date", d.date),
      ("status", d.status.name), ("url", d.url)] ++
    optional "keywords"
      (fun k => Json.mkObj [("section", k.section), ("statement", k.statement)]) d.keywords

def actor (a : Actor) : Json := Json.mkObj [("name", a.name), ("title", a.title)]

def subject : Subject → Json
  | .unspecified => kinded "unspecified" []
  | .actor n => kinded "actor" [("name", n)]

def requirement (r : Requirement) : Json :=
  Json.mkObj <|
    [("id", Json.str r.id), ("title", r.title), ("document", r.document), ("section", r.section),
      ("level", r.level.name), ("subject", subject r.subject), ("condition", r.condition),
      ("quote", r.quote), ("verified", Json.bool r.verified)] ++
    optional "under" Json.str r.under

def designDecision (d : DesignDecision) : Json :=
  Json.mkObj
    [("id", d.id), ("summary", d.summary), ("reason", d.reason), ("relates", strings d.relates)]

def treatment : Treatment → Json
  | .asRequired => kinded "asRequired" []
  | .«partial» r => kinded "partial" [("reason", r)]
  | .stricter r => kinded "stricter" [("reason", r)]

def basisItem : BasisItem → Json
  | .requirement id t => kinded "requirement" [("id", id), ("treatment", treatment t)]
  | .decision id => kinded "decision" [("id", id)]

def basis (b : Basis) : Json :=
  Json.mkObj [("id", b.id), ("title", b.title), ("items", list basisItem b.items)]

def param (p : Param) : Json := Json.mkObj [("name", p.name), ("ty", ty p.ty)]

def requires (r : Requires) : Json :=
  Json.mkObj [("prop", proposition r.prop), ("text", r.text)]

def functionParam (p : FunctionParam) : Json :=
  Json.mkObj <| [("name", Json.str p.name), ("ty", ty p.ty)] ++
    optional "requires" requires p.requires

def unionCase (c : UnionCase) : Json :=
  Json.mkObj <| [("name", Json.str c.name)] ++ optional "payload" ty c.payload

def typeShape : TypeShape → String × List (String × Json)
  | .identifier => ("identifier", [])
  | .text charset length uri =>
    ("text", [("uri", Json.bool uri)] ++ optional "charset" (fun c => Json.str c.name) charset ++
      optional "length" (fun l => Json.mkObj [("min", Json.num l.min), ("max", Json.num l.max)])
        length)
  | .enum cases => ("enum", [("cases", strings cases)])
  | .union cases => ("union", [("cases", list unionCase cases)])
  | .record fields => ("record", [("fields", list param fields)])
  | .duration => ("duration", [])

def typeDecl (t : TypeDecl) : Json :=
  let (kind, fields) := typeShape t.shape
  kinded kind <| [("name", Json.str t.name), ("missing", expr t.missing)] ++ fields ++
    optional "basis" Json.str t.basis

def external (x : External) : Json :=
  Json.mkObj
    [("name", x.name), ("summary", x.summary), ("params", list param x.params),
      ("returns", ty x.returns), ("basis", x.basis)]

def constant (c : Constant) : Json :=
  Json.mkObj [("name", c.name), ("ty", ty c.ty), ("value", expr c.value), ("basis", c.basis)]

def choices (c : Choices) : Json :=
  Json.mkObj <| [("name", Json.str c.name), ("ty", ty c.ty), ("value", expr c.value)] ++
    optional "basis" Json.str c.basis

def parameter (p : Parameter) : Json :=
  Json.mkObj <| [("name", Json.str p.name), ("ty", ty p.ty)] ++ optional "sample" expr p.sample ++
    optional "checkedBy" Json.str p.checkedBy ++ optional "basis" Json.str p.basis

def evidence : Evidence → Json
  | .notModeled => kinded "notModeled" []
  | .shownBy i => kinded "shownBy" [("invariant", i)]

def stance (s : Stance) : Json :=
  Json.mkObj [("actor", s.actor), ("text", s.text), ("evidence", evidence s.evidence)]

def settingOption (o : SettingOption) : Json :=
  Json.mkObj [("name", o.name), ("summary", o.summary), ("stances", list stance o.stances)]

def setting (s : Setting) : Json :=
  Json.mkObj
    [("name", s.name), ("summary", s.summary), ("within", s.within),
      ("affects", strings s.affects), ("default", s.default),
      ("options", list settingOption s.options)]

def event (e : Event) : Json :=
  Json.mkObj [("name", e.name), ("fields", list param e.fields), ("maker", e.maker)]

def stateVar (v : StateVar) : Json :=
  Json.mkObj [("name", v.name), ("ty", ty v.ty), ("initial", expr v.initial)]

def group (g : Group) : Json :=
  Json.mkObj [("name", g.name), ("variables", strings g.variables)]

def function (f : Function) : Json :=
  Json.mkObj <|
    [("name", Json.str f.name), ("summary", f.summary), ("params", list functionParam f.params),
      ("uses", strings f.uses), ("returns", ty f.returns), ("body", expr f.body)] ++
    optional "basis" Json.str f.basis

def application (a : Application) : Json :=
  Json.mkObj
    [("event", a.event), ("binder", a.binder), ("steps", list stmt a.steps),
      ("unchanged", strings a.unchanged)]

def transition (t : Transition) : Json :=
  Json.mkObj <|
    [("name", Json.str t.name), ("params", list param t.params), ("binds", list bind t.binds),
      ("steps", list stmt t.steps), ("usesHistory", Json.bool t.usesHistory),
      ("uses", strings t.uses)] ++
    optional "additional" ty t.additional

def response : Response → Json
  | .withoutResponse r => kinded "withoutResponse" [("reason", r)]

def action (a : Action) : Json :=
  Json.mkObj <|
    [("name", Json.str a.name), ("summary", a.summary), ("attacker", Json.bool a.attacker),
      ("binds", list bind a.binds), ("steps", list stmt a.steps),
      ("usesHistory", Json.bool a.usesHistory), ("uses", strings a.uses)] ++
    optional "response" response a.response

def settingChoice (c : SettingChoice) : Json :=
  Json.mkObj [("setting", c.setting), ("option", c.option)]

def failsUnder (f : FailsUnder) : Json :=
  Json.mkObj [("option", f.option), ("counterexample", f.counterexample)]

def invariant (i : Invariant) : Json :=
  Json.mkObj <|
    [("name", Json.str i.name), ("basis", i.basis), ("formula", expr i.formula),
      ("failsUnder", list failsUnder i.failsUnder)] ++
    optional "when" settingChoice i.when

def claim (c : Claim) : Json :=
  Json.mkObj
    [("title", c.title), ("proof", c.proof.name), ("variables", list param c.variables),
      ("premise", proposition c.premise), ("conclusion", proposition c.conclusion)]

def actionStep (s : ActionStep) : Json :=
  Json.mkObj [("action", s.action), ("args", list named s.args)]

def assignment (a : Assignment) : Json :=
  Json.mkObj [("variable", a.variable), ("value", expr a.value)]

def counterexample (c : Counterexample) : Json :=
  Json.mkObj
    [("name", c.name), ("settings", list settingChoice c.settings),
      ("start", list assignment c.start), ("steps", list actionStep c.steps)]

def model (m : Model) : Json :=
  Json.mkObj
    [("format", format), ("version", Json.num version),
      ("documents", list document m.documents), ("actors", list actor m.actors),
      ("requirements", list requirement m.requirements),
      ("designDecisions", list designDecision m.designDecisions), ("bases", list basis m.bases),
      ("types", list typeDecl m.types), ("externals", list external m.externals),
      ("constants", list constant m.constants), ("choices", list choices m.choices),
      ("parameters", list parameter m.parameters), ("settings", list setting m.settings),
      ("events", list event m.events), ("state", list stateVar m.state),
      ("groups", list group m.groups), ("history", strings m.history),
      ("functions", list function m.functions),
      ("applications", list application m.applications),
      ("transitions", list transition m.transitions), ("actions", list action m.actions),
      ("invariants", list invariant m.invariants), ("claims", list claim m.claims),
      ("counterexamples", list counterexample m.counterexamples)]

end Encode

structure DecodeError where
  path : String
  message : String
  deriving Inhabited, BEq

instance : ToString DecodeError := ⟨fun e => s!"{e.path}: {e.message}"⟩

namespace Decode

abbrev Decoder (α : Type) := String → Json → Except DecodeError α

private def fail {α : Type} (path message : String) : Except DecodeError α :=
  .error { path, message }

private def found : Json → String
  | .null => "null"
  | .bool _ => "a boolean"
  | .num _ => "a number"
  | .str _ => "a string"
  | .arr _ => "an array"
  | .obj _ => "an object"

private def mismatch {α : Type} (path expected : String) (j : Json) : Except DecodeError α :=
  fail path s!"expected {expected}, found {found j}"

private def string : Decoder String := fun path j =>
  match j with
  | .str s => .ok s
  | j => mismatch path "a string" j

private def boolean : Decoder Bool := fun path j =>
  match j with
  | .bool b => .ok b
  | j => mismatch path "a boolean" j

private def integer : Decoder Int := fun path j =>
  match j with
  | .num n =>
    if n.exponent != 0 then fail path "expected an integer, found a fractional number"
    else if n.mantissa.natAbs > maxInt then
      fail path s!"the integer is outside the range -{maxInt}..{maxInt}"
    else .ok n.mantissa
  | j => mismatch path "an integer" j

private def natural : Decoder Nat := fun path j => do
  let i ← integer path j
  if i < 0 then fail path "expected a non-negative integer" else .ok i.toNat

private def list {α : Type} (item : Decoder α) : Decoder (List α) := fun path j =>
  match j with
  | .arr items => items.toList.zipIdx.mapM fun (x, i) => item s!"{path}[{i}]" x
  | j => mismatch path "an array" j

private def strings : Decoder (List String) := list string

private def enumerated {α : Type} (what : String) (all : List α) (name : α → String) :
    Decoder α := fun path j => do
  let s ← string path j
  match all.find? (name · == s) with
  | some v => .ok v
  | none => fail path s!"unknown {what} \"{s}\""

structure Fields where
  path : String
  entries : List (String × Json)

private def object (path : String) (j : Json) (keys : List String) :
    Except DecodeError Fields :=
  match j with
  | .obj kvs =>
    let entries := kvs.toList
    match entries.find? fun (k, _) => !keys.contains k with
    | some (k, _) => fail path s!"unknown key \"{k}\""
    | none => .ok { path, entries }
  | j => mismatch path "an object" j

private def Fields.req {α : Type} (o : Fields) (key : String) (d : Decoder α) :
    Except DecodeError α :=
  match o.entries.lookup key with
  | some v => d s!"{o.path}.{key}" v
  | none => fail o.path s!"missing key \"{key}\""

private def Fields.opt {α : Type} (o : Fields) (key : String) (d : Decoder α) :
    Except DecodeError (Option α) :=
  match o.entries.lookup key with
  | some v => some <$> d s!"{o.path}.{key}" v
  | none => .ok none

private def kindOf (path : String) (j : Json) : Except DecodeError String :=
  match j with
  | .obj kvs =>
    match kvs.get? "kind" with
    | some v => string s!"{path}.kind" v
    | none => fail path "missing key \"kind\""
  | j => mismatch path "an object" j

private def unknownKind {α : Type} (path what kind : String) : Except DecodeError α :=
  fail s!"{path}.kind" s!"unknown {what} kind \"{kind}\""

private def variant (path : String) (j : Json) (keys : List String) :
    Except DecodeError Fields :=
  object path j ("kind" :: keys)

private def branch {α : Type} (key : String) (body : Decoder α) : Decoder (Branch α) :=
  fun path j => do
    let o ← object path j ["variant", "binder", key]
    return { variant := ← o.req "variant" string, binder := ← o.opt "binder" string,
             body := ← o.req key body }

partial def ty : Decoder Ty := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "bool" => discard <| fields []; return .bool
  | "int" => discard <| fields []; return .int
  | "named" => let o ← fields ["name"]; return .named (← o.req "name" string)
  | "set" => let o ← fields ["elem"]; return .set (← o.req "elem" ty)
  | "option" => let o ← fields ["inner"]; return .option (← o.req "inner" ty)
  | "result" =>
    let o ← fields ["ok", "err"]
    return .result (← o.req "ok" ty) (← o.req "err" ty)
  | "map" =>
    let o ← fields ["key", "value"]
    return .map (← o.req "key" ty) (← o.req "value" ty)
  | "outcome" =>
    let o ← fields ["ok", "err", "recorded", "failures"]
    return .outcome (← o.req "ok" ty) (← o.req "err" ty) (← o.req "recorded" string)
      (← o.req "failures" strings)
  | kind => unknownKind path "type" kind

mutual

partial def named : Decoder (Named Expr) := fun path j => do
  let o ← object path j ["name", "value"]
  return { name := ← o.req "name" string, value := ← o.req "value" expr }

partial def entry : Decoder (MapEntry Expr) := fun path j => do
  let o ← object path j ["key", "value"]
  return { key := ← o.req "key" expr, value := ← o.req "value" expr }

partial def expr : Decoder Expr := fun path j => do
  let fields := variant path j
  let named1 (make : String → Expr) : Except DecodeError Expr := do
    let o ← fields ["name"]
    return make (← o.req "name" string)
  let two (a b : String) (make : Expr → Expr → Expr) : Except DecodeError Expr := do
    let o ← fields [a, b]
    return make (← o.req a expr) (← o.req b expr)
  let result (make : Expr → Ty → Ty → Expr) : Except DecodeError Expr := do
    let o ← fields ["value", "okTy", "errTy"]
    return make (← o.req "value" expr) (← o.req "okTy" ty) (← o.req "errTy" ty)
  match ← kindOf path j with
  | "local" => named1 .«local»
  | "state" => named1 .state
  | "const" => named1 .const
  | "parameter" => named1 .parameter
  | "choices" => named1 .choices
  | "setting" => named1 .setting
  | "bool" => let o ← fields ["value"]; return .bool (← o.req "value" boolean)
  | "int" => let o ← fields ["value"]; return .int (← o.req "value" integer)
  | "text" =>
    let o ← fields ["type", "value"]
    return .text (← o.req "type" string) (← o.req "value" string)
  | "duration" => let o ← fields ["seconds"]; return .duration (← o.req "seconds" natural)
  | "none" => let o ← fields ["inner"]; return .none (← o.req "inner" ty)
  | "some" => let o ← fields ["value"]; return .some (← o.req "value" expr)
  | "ok" => result .ok
  | "err" => result .err
  | "outcomeOk" =>
    let o ← fields ["value", "okTy", "errTy", "recordedTy"]
    return .outcomeOk (← o.req "value" expr) (← o.req "okTy" ty) (← o.req "errTy" ty)
      (← o.req "recordedTy" string)
  | "failed" =>
    let o ← fields ["error", "okTy", "errTy", "recordedTy"]
    return .failed (← o.req "error" expr) (← o.req "okTy" ty) (← o.req "errTy" ty)
      (← o.req "recordedTy" string)
  | "recorded" =>
    let o ← fields ["error", "event", "okTy", "errTy", "recordedTy"]
    return .recorded (← o.req "error" expr) (← o.req "event" expr) (← o.req "okTy" ty)
      (← o.req "errTy" ty) (← o.req "recordedTy" string)
  | "variant" =>
    let o ← fields ["type", "name", "payload"]
    return .variant (← o.req "type" string) (← o.req "name" string) (← o.opt "payload" expr)
  | "record" =>
    let o ← fields ["type", "fields"]
    return .record (← o.req "type" string) (← o.req "fields" (list named))
  | "with" =>
    let o ← fields ["type", "target", "updates"]
    return .«with» (← o.req "type" string) (← o.req "target" expr)
      (← o.req "updates" (list named))
  | "field" =>
    let o ← fields ["type", "target", "name"]
    return .field (← o.req "type" string) (← o.req "target" expr) (← o.req "name" string)
  | "setLit" =>
    let o ← fields ["elem", "items"]
    return .setLit (← o.req "elem" ty) (← o.req "items" (list expr))
  | "mapLit" =>
    let o ← fields ["key", "value", "entries"]
    return .mapLit (← o.req "key" ty) (← o.req "value" ty) (← o.req "entries" (list entry))
  | "mapGet" => two "map" "key" .mapGet
  | "mapPut" =>
    let o ← fields ["map", "key", "value"]
    return .mapPut (← o.req "map" expr) (← o.req "key" expr) (← o.req "value" expr)
  | "mapKeys" => let o ← fields ["map"]; return .mapKeys (← o.req "map" expr)
  | "contains" => two "set" "item" .contains
  | "union" => two "left" "right" .union
  | "happened" => let o ← fields ["event"]; return .happened (← o.req "event" string)
  | "not" => let o ← fields ["operand"]; return .not (← o.req "operand" expr)
  | "binary" =>
    let o ← fields ["op", "left", "right"]
    return .binary (← o.req "op" (enumerated "operator" BinOp.all BinOp.name))
      (← o.req "left" expr) (← o.req "right" expr)
  | "seconds" => let o ← fields ["value"]; return .seconds (← o.req "value" expr)
  | "if" =>
    let o ← fields ["cond", "whenTrue", "whenFalse"]
    return .«if» (← o.req "cond" expr) (← o.req "whenTrue" expr) (← o.req "whenFalse" expr)
  | "quantify" =>
    let o ← fields ["op", "set", "param", "body"]
    return .quantify (← o.req "op" (enumerated "quantifier" Quantifier.all Quantifier.name))
      (← o.req "set" expr) (← o.req "param" string) (← o.req "body" expr)
  | "match" =>
    let o ← fields ["scrutinee", "scrutineeTy", "branches"]
    return .«match» (← o.req "scrutinee" expr) (← o.req "scrutineeTy" ty)
      (← o.req "branches" (list (branch "body" expr)))
  | "call" =>
    let o ← fields ["fn", "args"]
    return .call (← o.req "fn" string) (← o.req "args" (list expr))
  | "external" =>
    let o ← fields ["name", "args"]
    return .external (← o.req "name" string) (← o.req "args" (list expr))
  | "marked" =>
    let o ← fields ["basis", "body"]
    return .marked (← o.req "basis" string) (← o.req "body" expr)
  | kind => unknownKind path "expression" kind

end

partial def proposition : Decoder Proposition := fun path j => do
  let fields := variant path j
  let two (make : Proposition → Proposition → Proposition) :
      Except DecodeError Proposition := do
    let o ← fields ["left", "right"]
    return make (← o.req "left" proposition) (← o.req "right" proposition)
  match ← kindOf path j with
  | "not" => let o ← fields ["operand"]; return .not (← o.req "operand" proposition)
  | "and" => two .and
  | "or" => two .or
  | "compare" =>
    let o ← fields ["op", "left", "right"]
    return .compare (← o.req "op" (enumerated "comparison" Cmp.all Cmp.name))
      (← o.req "left" expr) (← o.req "right" expr)
  | "isError" => let o ← fields ["value"]; return .isError (← o.req "value" expr)
  | "isDisabled" =>
    let o ← fields ["transition", "args"]
    return .isDisabled (← o.req "transition" string) (← o.req "args" (list expr))
  | "holds" => let o ← fields ["value"]; return .holds (← o.req "value" expr)
  | kind => unknownKind path "proposition" kind

partial def stmt : Decoder Stmt := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "require" => let o ← fields ["cond"]; return .require (← o.req "cond" expr)
  | "assign" =>
    let o ← fields ["variable", "value"]
    return .assign (← o.req "variable" string) (← o.req "value" expr)
  | "also" => let o ← fields ["value"]; return .also (← o.req "value" expr)
  | "disabled" => discard <| fields []; return .disabled
  | "apply" =>
    let o ← fields ["event", "value"]
    return .apply (← o.req "event" string) (← o.req "value" expr)
  | "match" =>
    let o ← fields ["scrutinee", "scrutineeTy", "branches"]
    return .«match» (← o.req "scrutinee" expr) (← o.req "scrutineeTy" ty)
      (← o.req "branches" (list (branch "steps" (list stmt))))
  | "run" =>
    let o ← fields ["transition", "args", "additional"]
    let additional : Decoder (Additional (List Stmt)) := fun path j => do
      let o ← object path j ["binder", "steps"]
      return { binder := ← o.req "binder" string, steps := ← o.req "steps" (list stmt) }
    return .run (← o.req "transition" string) (← o.req "args" (list expr))
      (← o.opt "additional" additional)
  | kind => unknownKind path "statement" kind

def bind : Decoder Bind := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "let" =>
    let o ← fields ["name", "value"]
    return .«let» (← o.req "name" string) (← o.req "value" expr)
  | "letKey" =>
    let o ← fields ["name", "map", "key"]
    return .letKey (← o.req "name" string) (← o.req "map" expr) (← o.req "key" expr)
  | "pick" =>
    let o ← fields ["name", "from", "generated"]
    return .pick (← o.req "name" string) (← o.req "from" expr) (← o.req "generated" boolean)
  | kind => unknownKind path "binding" kind

def keywords : Decoder Keywords := fun path j => do
  let o ← object path j ["section", "statement"]
  return { «section» := ← o.req "section" string, statement := ← o.req "statement" string }

def document : Decoder Document := fun path j => do
  let o ← object path j ["id", "title", "version", "date", "status", "url", "keywords"]
  return {
    id := ← o.req "id" string, title := ← o.req "title" string,
    version := ← o.req "version" string, date := ← o.req "date" string,
    status := ← o.req "status"
      (enumerated "document status" DocumentStatus.all DocumentStatus.name),
    url := ← o.req "url" string, keywords := ← o.opt "keywords" keywords }

def actor : Decoder Actor := fun path j => do
  let o ← object path j ["name", "title"]
  return { name := ← o.req "name" string, title := ← o.req "title" string }

def subject : Decoder Subject := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "unspecified" => discard <| fields []; return .unspecified
  | "actor" => let o ← fields ["name"]; return .actor (← o.req "name" string)
  | kind => unknownKind path "subject" kind

def requirement : Decoder Requirement := fun path j => do
  let o ← object path j
    ["id", "title", "document", "section", "level", "under", "subject", "condition", "quote",
      "verified"]
  return {
    id := ← o.req "id" string, title := ← o.req "title" string,
    document := ← o.req "document" string, «section» := ← o.req "section" string,
    level := ← o.req "level" (enumerated "level" Level.all Level.name),
    under := ← o.opt "under" string, subject := ← o.req "subject" subject,
    condition := ← o.req "condition" string, quote := ← o.req "quote" string,
    verified := ← o.req "verified" boolean }

def designDecision : Decoder DesignDecision := fun path j => do
  let o ← object path j ["id", "summary", "reason", "relates"]
  return {
    id := ← o.req "id" string, summary := ← o.req "summary" string,
    reason := ← o.req "reason" string, relates := ← o.req "relates" strings }

def treatment : Decoder Treatment := fun path j => do
  let fields := variant path j
  let reasoned (make : String → Treatment) : Except DecodeError Treatment := do
    let o ← fields ["reason"]
    return make (← o.req "reason" string)
  match ← kindOf path j with
  | "asRequired" => discard <| fields []; return .asRequired
  | "partial" => reasoned .«partial»
  | "stricter" => reasoned .stricter
  | kind => unknownKind path "treatment" kind

def basisItem : Decoder BasisItem := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "requirement" =>
    let o ← fields ["id", "treatment"]
    return .requirement (← o.req "id" string) (← o.req "treatment" treatment)
  | "decision" => let o ← fields ["id"]; return .decision (← o.req "id" string)
  | kind => unknownKind path "basis item" kind

def basis : Decoder Basis := fun path j => do
  let o ← object path j ["id", "title", "items"]
  return {
    id := ← o.req "id" string, title := ← o.req "title" string,
    items := ← o.req "items" (list basisItem) }

def param : Decoder Param := fun path j => do
  let o ← object path j ["name", "ty"]
  return { name := ← o.req "name" string, ty := ← o.req "ty" ty }

def requires : Decoder Requires := fun path j => do
  let o ← object path j ["prop", "text"]
  return { prop := ← o.req "prop" proposition, text := ← o.req "text" string }

def functionParam : Decoder FunctionParam := fun path j => do
  let o ← object path j ["name", "ty", "requires"]
  return {
    name := ← o.req "name" string, ty := ← o.req "ty" ty,
    requires := ← o.opt "requires" requires }

def unionCase : Decoder UnionCase := fun path j => do
  let o ← object path j ["name", "payload"]
  return { name := ← o.req "name" string, payload := ← o.opt "payload" ty }

def lengthRange : Decoder LengthRange := fun path j => do
  let o ← object path j ["min", "max"]
  return { min := ← o.req "min" natural, max := ← o.req "max" natural }

def typeDecl : Decoder TypeDecl := fun path j => do
  let fields (keys : List String) := variant path j (["name", "missing", "basis"] ++ keys)
  let make (o : Fields) (shape : TypeShape) : Except DecodeError TypeDecl := do
    return {
      name := ← o.req "name" string, shape, missing := ← o.req "missing" expr,
      basis := ← o.opt "basis" string }
  match ← kindOf path j with
  | "identifier" => make (← fields []) .identifier
  | "text" =>
    let o ← fields ["charset", "length", "uri"]
    make o <| .text (← o.opt "charset" (enumerated "character set" Charset.all Charset.name))
      (← o.opt "length" lengthRange) (← o.req "uri" boolean)
  | "enum" =>
    let o ← fields ["cases"]
    make o <| .enum (← o.req "cases" strings)
  | "union" =>
    let o ← fields ["cases"]
    make o <| .union (← o.req "cases" (list unionCase))
  | "record" =>
    let o ← fields ["fields"]
    make o <| .record (← o.req "fields" (list param))
  | "duration" => make (← fields []) .duration
  | kind => unknownKind path "type declaration" kind

def external : Decoder External := fun path j => do
  let o ← object path j ["name", "summary", "params", "returns", "basis"]
  return {
    name := ← o.req "name" string, summary := ← o.req "summary" string,
    params := ← o.req "params" (list param), returns := ← o.req "returns" ty,
    basis := ← o.req "basis" string }

def constant : Decoder Constant := fun path j => do
  let o ← object path j ["name", "ty", "value", "basis"]
  return {
    name := ← o.req "name" string, ty := ← o.req "ty" ty, value := ← o.req "value" expr,
    basis := ← o.req "basis" string }

def choices : Decoder Choices := fun path j => do
  let o ← object path j ["name", "ty", "value", "basis"]
  return {
    name := ← o.req "name" string, ty := ← o.req "ty" ty, value := ← o.req "value" expr,
    basis := ← o.opt "basis" string }

def parameter : Decoder Parameter := fun path j => do
  let o ← object path j ["name", "ty", "sample", "checkedBy", "basis"]
  return {
    name := ← o.req "name" string, ty := ← o.req "ty" ty, sample := ← o.opt "sample" expr,
    checkedBy := ← o.opt "checkedBy" string, basis := ← o.opt "basis" string }

def evidence : Decoder Evidence := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "notModeled" => discard <| fields []; return .notModeled
  | "shownBy" => let o ← fields ["invariant"]; return .shownBy (← o.req "invariant" string)
  | kind => unknownKind path "evidence" kind

def stance : Decoder Stance := fun path j => do
  let o ← object path j ["actor", "text", "evidence"]
  return {
    actor := ← o.req "actor" string, text := ← o.req "text" string,
    evidence := ← o.req "evidence" evidence }

def settingOption : Decoder SettingOption := fun path j => do
  let o ← object path j ["name", "summary", "stances"]
  return {
    name := ← o.req "name" string, summary := ← o.req "summary" string,
    stances := ← o.req "stances" (list stance) }

def setting : Decoder Setting := fun path j => do
  let o ← object path j ["name", "summary", "within", "affects", "default", "options"]
  return {
    name := ← o.req "name" string, summary := ← o.req "summary" string,
    within := ← o.req "within" string, affects := ← o.req "affects" strings,
    default := ← o.req "default" string, options := ← o.req "options" (list settingOption) }

def event : Decoder Event := fun path j => do
  let o ← object path j ["name", "fields", "maker"]
  return {
    name := ← o.req "name" string, fields := ← o.req "fields" (list param),
    maker := ← o.req "maker" string }

def stateVar : Decoder StateVar := fun path j => do
  let o ← object path j ["name", "ty", "initial"]
  return {
    name := ← o.req "name" string, ty := ← o.req "ty" ty, initial := ← o.req "initial" expr }

def group : Decoder Group := fun path j => do
  let o ← object path j ["name", "variables"]
  return { name := ← o.req "name" string, variables := ← o.req "variables" strings }

def function : Decoder Function := fun path j => do
  let o ← object path j ["name", "summary", "params", "uses", "returns", "body", "basis"]
  return {
    name := ← o.req "name" string, summary := ← o.req "summary" string,
    params := ← o.req "params" (list functionParam), uses := ← o.req "uses" strings,
    returns := ← o.req "returns" ty, body := ← o.req "body" expr,
    basis := ← o.opt "basis" string }

def application : Decoder Application := fun path j => do
  let o ← object path j ["event", "binder", "steps", "unchanged"]
  return {
    event := ← o.req "event" string, binder := ← o.req "binder" string,
    steps := ← o.req "steps" (list stmt), unchanged := ← o.req "unchanged" strings }

def transition : Decoder Transition := fun path j => do
  let o ← object path j
    ["name", "params", "binds", "steps", "additional", "usesHistory", "uses"]
  return {
    name := ← o.req "name" string, params := ← o.req "params" (list param),
    binds := ← o.req "binds" (list bind), steps := ← o.req "steps" (list stmt),
    additional := ← o.opt "additional" ty, usesHistory := ← o.req "usesHistory" boolean,
    uses := ← o.req "uses" strings }

def response : Decoder Response := fun path j => do
  let fields := variant path j
  match ← kindOf path j with
  | "withoutResponse" =>
    let o ← fields ["reason"]
    return .withoutResponse (← o.req "reason" string)
  | kind => unknownKind path "response" kind

def action : Decoder Action := fun path j => do
  let o ← object path j
    ["name", "summary", "attacker", "binds", "steps", "usesHistory", "uses", "response"]
  return {
    name := ← o.req "name" string, summary := ← o.req "summary" string,
    attacker := ← o.req "attacker" boolean, binds := ← o.req "binds" (list bind),
    steps := ← o.req "steps" (list stmt), usesHistory := ← o.req "usesHistory" boolean,
    uses := ← o.req "uses" strings, response := ← o.opt "response" response }

def settingChoice : Decoder SettingChoice := fun path j => do
  let o ← object path j ["setting", "option"]
  return { setting := ← o.req "setting" string, option := ← o.req "option" string }

def failsUnder : Decoder FailsUnder := fun path j => do
  let o ← object path j ["option", "counterexample"]
  return {
    option := ← o.req "option" string, counterexample := ← o.req "counterexample" string }

def invariant : Decoder Invariant := fun path j => do
  let o ← object path j ["name", "basis", "formula", "when", "failsUnder"]
  return {
    name := ← o.req "name" string, basis := ← o.req "basis" string,
    formula := ← o.req "formula" expr, «when» := ← o.opt "when" settingChoice,
    failsUnder := ← o.req "failsUnder" (list failsUnder) }

def claim : Decoder Claim := fun path j => do
  let o ← object path j ["title", "proof", "variables", "premise", "conclusion"]
  return {
    title := ← o.req "title" string,
    proof := ← o.req "proof" (enumerated "proof status" ClaimProof.all ClaimProof.name),
    variables := ← o.req "variables" (list param),
    premise := ← o.req "premise" proposition,
    conclusion := ← o.req "conclusion" proposition }

def actionStep : Decoder ActionStep := fun path j => do
  let o ← object path j ["action", "args"]
  return { action := ← o.req "action" string, args := ← o.req "args" (list named) }

def assignment : Decoder Assignment := fun path j => do
  let o ← object path j ["variable", "value"]
  return { «variable» := ← o.req "variable" string, value := ← o.req "value" expr }

def counterexample : Decoder Counterexample := fun path j => do
  let o ← object path j ["name", "settings", "start", "steps"]
  return {
    name := ← o.req "name" string, settings := ← o.req "settings" (list settingChoice),
    start := ← o.req "start" (list assignment), steps := ← o.req "steps" (list actionStep) }

private def header (j : Json) : Except DecodeError Unit := do
  let .obj kvs := j | mismatch "$" "an object" j
  let read : Fields := { path := "$", entries := kvs.toList }
  let found ← read.req "format" string
  unless found == format do fail "$.format" s!"unsupported format \"{found}\""
  let found ← read.req "version" natural
  unless found == version do fail "$.version" s!"unsupported version {found}"

def model (j : Json) : Except DecodeError Model := do
  header j
  let o ← object "$" j
    ["format", "version", "documents", "actors", "requirements", "designDecisions", "bases",
      "types", "externals", "constants", "choices", "parameters", "settings", "events", "state",
      "groups", "history", "functions", "applications", "transitions", "actions", "invariants",
      "claims", "counterexamples"]
  return {
    documents := ← o.req "documents" (list document),
    actors := ← o.req "actors" (list actor),
    requirements := ← o.req "requirements" (list requirement),
    designDecisions := ← o.req "designDecisions" (list designDecision),
    bases := ← o.req "bases" (list basis),
    types := ← o.req "types" (list typeDecl),
    externals := ← o.req "externals" (list external),
    constants := ← o.req "constants" (list constant),
    choices := ← o.req "choices" (list choices),
    parameters := ← o.req "parameters" (list parameter),
    settings := ← o.req "settings" (list setting),
    events := ← o.req "events" (list event),
    state := ← o.req "state" (list stateVar),
    groups := ← o.req "groups" (list group),
    history := ← o.req "history" strings,
    functions := ← o.req "functions" (list function),
    applications := ← o.req "applications" (list application),
    transitions := ← o.req "transitions" (list transition),
    actions := ← o.req "actions" (list action),
    invariants := ← o.req "invariants" (list invariant),
    claims := ← o.req "claims" (list claim),
    counterexamples := ← o.req "counterexamples" (list counterexample) }

end Decode

def encode (m : Model) : Json := Encode.model m

def render (m : Model) : String := (encode m).pretty ++ "\n"

def decode (j : Json) : Except DecodeError Model := Decode.model j

def parse (text : String) : Except DecodeError Model :=
  match Json.parse text with
  | .error e => .error { path := "$", message := s!"invalid JSON: {e}" }
  | .ok j => decode j

end Saniwa.Ir
