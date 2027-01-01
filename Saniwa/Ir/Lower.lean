import Saniwa.Core
import Saniwa.Ir.Json
import Saniwa.Ir.Validate

namespace Saniwa.Ir.Lower

open Lean (Json)

structure Index where
  types : Std.HashMap String Core.TypeDecl := {}
  events : Std.HashSet String := {}
  values : Std.HashMap String Core.ValueDecl := {}
  requirements : Std.HashSet String := {}
  designDecisions : Std.HashSet String := {}
  bases : Std.HashSet String := {}
  externals : Std.HashSet String := {}
  hasState : Bool := false

private def Index.add (ix : Index) : Core.Decl → Index
  | .typeDecl t => { ix with types := ix.types.insert t.name t }
  | .event name .. => { ix with events := ix.events.insert name }
  | .valueDecl v => { ix with values := ix.values.insert v.name v }
  | .state .. => { ix with hasState := true }
  | .external d => { ix with externals := ix.externals.insert d.name }
  | .source (.requirement r) => { ix with requirements := ix.requirements.insert r.id }
  | .source (.designDecision d) => { ix with designDecisions := ix.designDecisions.insert d.id }
  | _ => ix

private structure St where
  label : String := ""
  problems : Array String := #[]
  missingBases : Array String := #[]
  used : List String := []
  locals : List (Nat × String) := []
  externals : List String := []

private abbrev M := ReaderT Index (StateM St)

private def reject (reason : String) : M Unit :=
  modify fun s =>
    let line := s!"- {s.label}: {reason}"
    if s.problems.contains line then s else { s with problems := s.problems.push line }

private def start (label : String) (externals : List String := []) : M Unit :=
  modify fun s => { s with label, used := [], locals := [], externals }

private def fresh (used : List String) (name : String) : String :=
  if used.contains name then
    let candidates := (List.range (used.length + 1)).map fun n => s!"{name}_{n + 2}"
    (candidates.find? (!used.contains ·)).getD name
  else name

private def bind (b : Core.Binder) : M String :=
  modifyGet fun s =>
    let name := fresh s.used b.name
    (name, { s with used := name :: s.used, locals := (b.id, name) :: s.locals })

private def localName (b : Core.Binder) : M String :=
  return ((← get).locals.lookup b.id).getD b.name

private def shapeOf (name : String) : M (Option Core.TypeShape) := do
  let ix ← read
  return ix.types[name]?.map Core.TypeDecl.shape

private def knownType (name : String) : M Unit := do
  let ix ← read
  unless ix.types.contains name || ix.events.contains name do
    reject s!"refers to the type {name}, which the model does not declare"

private def needsWorld : M Unit := do
  unless (← read).hasState do
    reject "refers to World, which the model does not declare with a state block"

private def useBasis (id : String) : M Unit := do
  unless (← read).bases.contains id || (← get).missingBases.contains id do
    modify fun s => { s with missingBases := s.missingBases.push id }

private def marked (mark : Option String) (body : Expr) : M Expr := do
  let some id := mark | return body
  useBasis id
  return .marked id body

private def ty : Saniwa.Ty → M Ty
  | .bool => return .bool
  | .int => return .int
  | .named n => do
    knownType n
    return .named n
  | .set e => return .set (← ty e)
  | .option i => return .option (← ty i)
  | .result o e => return .result (← ty o) (← ty e)
  | .map k v => return .map (← ty k) (← ty v)
  | .outcome o e r failures => do
    knownType r
    return .outcome (← ty o) (← ty e) r failures

private def requireDeclared (t : Saniwa.Ty) : M Unit :=
  (Core.namedIn t).forM fun n => unless n == "Duration" do knownType n

private def typeName : Saniwa.Ty → M String
  | .named n => do
    knownType n
    return n
  | t => do
    reject s!"needs a declared type here, but the type is {Core.showTy t}"
    return ""

private partial def missing : Saniwa.Ty → M Expr
  | .bool => return .bool false
  | .int => return .int 0
  | .option i => return .none (← ty i)
  | .set e => return .setLit (← ty e) []
  | .map k v => return .mapLit (← ty k) (← ty v) []
  | .named n => do
    match ← shapeOf n with
    | some .identifier | some (.text ..) => return .text n ""
    | some (.enum (first :: _)) => return .variant n first none
    | some (.union ((first, payload) :: _)) => return .variant n first (← payload.mapM missing)
    | some (.record fields) =>
      return .record n (← fields.mapM fun (f, t) => return ⟨f, ← missing t⟩)
    | some .duration => return .duration 0
    | _ =>
      knownType n
      return .bool false
  | t => do
    reject s!"has a value of type {Core.showTy t}, which has no missing value"
    return .bool false

private partial def resolve (values : Std.HashMap String Core.ValueDecl) (e : Core.Expr) :
    Core.Expr :=
  match e with
  | .marked _ _ body => resolve values body
  | .const _ name => (values[name]?.map fun v => resolve values v.value).getD e
  | .field _ target name =>
    match resolve values target with
    | .record _ _ fields =>
      ((fields.find? (·.1 == name)).map fun f => resolve values f.2.2).getD e
    | _ => e
  | .update _ target name _ value =>
    match resolve values target with
    | .record i type fields =>
      .record i type (fields.map fun (n, ref, v) => (n, ref, if n == name then value else v))
    | _ => e
  | _ => e

private partial def apart (values : Std.HashMap String Core.ValueDecl) (a b : Core.Expr) : Bool :=
  let go := apart values
  let notIn (xs ys : Array Core.Expr) : Bool := xs.any fun x => ys.all (go x)
  let entryNotIn (xs ys : Array (Core.Expr × Core.Expr)) : Bool :=
    xs.any fun (k, v) => ys.all fun (k', v') => go k k' || go v v'
  match resolve values a, resolve values b with
  | .bool _ x, .bool _ y => x != y
  | .int _ x, .int _ y => x != y
  | .text _ x, .text _ y => x != y
  | .durationLit _ x, .durationLit _ y => x != y
  | .none _, .some .. => true
  | .some .., .none _ => true
  | .some _ x, .some _ y => go x y
  | .ctor _ _ x p, .ctor _ _ y q =>
    x != y || match p, q with
      | some p, some q => go p q
      | _, _ => false
  | .record _ _ xs, .record _ _ ys =>
    xs.any fun (f, _, v) => ys.any fun (g, _, w) => f == g && go v w
  | .setLit _ xs, .setLit _ ys => notIn xs ys || notIn ys xs
  | .mapLit _ xs, .mapLit _ ys => entryNotIn xs ys || entryNotIn ys xs
  | _, _ => false

private def distinctKeys (entries : Array (Core.Expr × Core.Expr)) : M Unit := do
  let values := (← read).values
  let keys := entries.toList.map (·.1)
  let rec all : List Core.Expr → Bool
    | [] => true
    | k :: rest => rest.all (apart values k) && all rest
  unless all keys do reject "has a map literal whose keys may be equal"

private partial def expr (e : Core.Expr) : M Expr := do
  requireDeclared e.ty
  match e with
  | .var _ b => return .«local» (← localName b)
  | .state _ name => return .state name
  | .happened _ event => return .happened event
  | .extern _ fn args => external fn args
  | .call _ rule args => return .call rule (← list args)
  | .bool _ value => return .bool value
  | .none i =>
    match i.ty with
    | .option inner => return .none (← ty inner)
    | t => return .none (← ty t)
  | .some _ value => return .some (← expr value)
  | .ctor _ type name payload =>
    knownType type
    return .variant type name (← payload.mapM expr)
  | .record _ type fields =>
    knownType type
    return .record type (← fields.toList.mapM fun (name, _, v) => return ⟨name, ← expr v⟩)
  | .update _ target field _ value =>
    let type ← typeName target.ty
    let target ← expr target
    return .«with» type target [⟨field, ← expr value⟩]
  | .field _ target name =>
    let type ← typeName target.ty
    return .field type (← expr target) name
  | .mapGet i map key =>
    let ix ← read
    let unreadable := match i.ty with
      | .result .. | .outcome .. => true
      | .named n => ix.events.contains n
      | _ => false
    if unreadable then
      reject s!"reads a map of {Core.showTy i.ty} values without a let statement, and such a value has no missing value"
    return .mapGet (← expr map) (← expr key)
  | .mapPut _ map key value => return .mapPut (← expr map) (← expr key) (← expr value)
  | .mapKeys _ map => return .mapKeys (← expr map)
  | .contains _ set item => return .contains (← expr set) (← expr item)
  | .not _ a => return .not (← expr a)
  | .and _ a b => binary .and a b
  | .or _ a b => binary .or a b
  | .implies _ a b => binary .implies a b
  | .eq _ a b => binary .eq a b
  | .lt _ a b => binary .lt a b
  | .le _ a b => binary .le a b
  | .gt _ a b => binary .gt a b
  | .ge _ a b => binary .ge a b
  | .add _ a b duration =>
    let a ← expr a
    let b ← expr b
    return .binary .add a (if duration then .seconds b else b)
  | .forAll _ b set body => quantify .«forall» b set body
  | .forSome _ b set body => quantify .«exists» b set body
  | .isSome _ scrutinee b body =>
    let value ← expr scrutinee
    let type ← ty scrutinee.ty
    let name ← bind b
    return .«match» value type [⟨"Some", some name, ← expr body⟩, ⟨"None", none, .bool false⟩]
  | .isCase _ scrutinee ctor cases b body =>
    let value ← expr scrutinee
    let type ← ty scrutinee.ty
    let name ← bind b
    let body ← expr body
    return .«match» value type <| cases.map fun c =>
      if c == ctor then ⟨c, some name, body⟩ else ⟨c, none, .bool false⟩
  | .ite _ cond mark a b =>
    let cond ← marked mark (← expr cond)
    return .«if» cond (← expr a) (← expr b)
  | .ok i value =>
    let value ← expr value
    let (okTy, errTy) ← resultSides i.ty
    return .ok value okTy errTy
  | .error i failure =>
    let failure ← expr failure
    let (okTy, errTy) ← resultSides i.ty
    return .err failure okTy errTy
  | .raw _ name _ =>
    reject s!"has the unchecked expression {name}"
    return .bool false
  | .text i value =>
    let type ← typeName i.ty
    if let some (.text _ _ true) := ← shapeOf type then
      unless value.isEmpty do
        reject s!"uses the string {value.quote} as a value of the URI type {type}, and saniwa cannot check the URI syntax"
    return .text type value
  | .const _ name =>
    match (← read).values[name]? with
    | some v => return if v.choices then .choices name else .const name
    | none =>
      reject s!"reads the constant {name}, which the model does not declare"
      return .const name
  | .int _ value => return .int value
  | .durationLit _ seconds => return .duration seconds
  | .seconds _ value => return .seconds (← expr value)
  | .setLit i items =>
    let elem ← match i.ty with
      | .set elem => ty elem
      | t => ty t
    return .setLit elem (← list items)
  | .mapLit i entries =>
    distinctKeys entries
    let (key, value) ← match i.ty with
      | .map k v => pure (← ty k, ← ty v)
      | t => pure (← ty t, ← ty t)
    return .mapLit key value (← entries.toList.mapM fun (k, v) => return ⟨← expr k, ← expr v⟩)
  | .marked _ mark body => marked (some mark) (← expr body)
where
  list (items : Array Core.Expr) : M (List Expr) := items.toList.mapM expr
  external (fn : String) (args : Array Core.Expr) : M Expr := do
    let args ← list args
    let declared := (← read).externals.contains fn && (← get).externals.contains fn
    if args.isEmpty then reject s!"reads the handwritten constant {fn}"
    else unless declared do reject s!"calls the handwritten external function {fn}"
    return .external fn args
  binary (op : BinOp) (a b : Core.Expr) : M Expr := return .binary op (← expr a) (← expr b)
  quantify (op : Quantifier) (b : Core.Binder) (set body : Core.Expr) : M Expr := do
    let set ← expr set
    let name ← bind b
    return .quantify op set name (← expr body)
  resultSides : Saniwa.Ty → M (Ty × Ty)
    | .result o e => return (← ty o, ← ty e)
    | .outcome o e .. => return (← ty o, ← ty e)
    | t => return (← ty t, ← ty t)

private partial def proposition : Core.Prop' → M Proposition
  | .not _ a => return .not (← proposition a)
  | .and _ a b => return .and (← proposition a) (← proposition b)
  | .or _ a b => return .or (← proposition a) (← proposition b)
  | .eq _ a b => compare .eq a b
  | .lt _ a b => compare .lt a b
  | .le _ a b => compare .le a b
  | .gt _ a b => compare .gt a b
  | .ge _ a b => compare .ge a b
  | .isError _ a => return .isError (← expr a)
  | .isDisabled _ transition args => return .isDisabled transition (← args.toList.mapM expr)
  | .holds _ a => return .holds (← expr a)
where
  compare (op : Cmp) (a b : Core.Expr) : M Proposition :=
    return .compare op (← expr a) (← expr b)

private def written (var : String) (type : Saniwa.Ty) : Core.Update → M Expr
  | .assign value => expr value
  | .put key value => return .mapPut (.state var) (← expr key) (← expr value)
  | .insert item cond => do
    let elem ← match type with
      | .set elem => ty elem
      | _ => ty item.ty
    let added := Expr.union (.state var) (.setLit elem [← expr item])
    match cond with
    | some c => return .«if» (← expr c) added (.state var)
    | none => return added

private partial def stmt : Core.Stmt → M Stmt
  | .require _ cond => return .require (← expr cond)
  | .write _ var type update => return .assign var (← written var type update)
  | .also _ arg => return .also (← expr arg)
  | .disabled _ => return .disabled
  | .apply _ event value => return .apply event (← expr value)
  | .cases _ scrutinee arms => do
    let value ← expr scrutinee
    let type ← ty scrutinee.ty
    let branches ← arms.toList.mapM fun (pattern, body) => do
      let binder ← pattern.binder.mapM bind
      return (⟨pattern.ctor, binder, ← body.toList.mapM stmt⟩ : Branch (List Stmt))
    return .«match» value type branches
  | .run _ transition args extra => do
    let args ← args.toList.mapM expr
    let extra := extra.filter fun (binder, body) => !(binder.ref.isMissing && body.isEmpty)
    let additional ← extra.mapM fun (binder, body) => do
      let name ← bind binder
      return (⟨name, ← body.toList.mapM stmt⟩ : Additional (List Stmt))
    return .run transition args additional

private def binding : Core.Bind → M Bind
  | .let_ b value => do
    let value ← expr value
    return .«let» (← bind b) value
  | .letKey b map key => do
    let map ← expr map
    let key ← expr key
    return .letKey (← bind b) map key
  | .pick b source generated => do
    let source ← expr source
    return .pick (← bind b) source generated

private def param (b : Core.Binder) : M Param := do
  let name ← bind b
  return { name, ty := ← ty b.ty }

private def function (d : Core.RuleDecl) : M Function := do
  start d.name d.usesExternals
  let names ← d.params.toList.mapM fun p => return (p, ← param p.binder)
  let params ← names.mapM fun (p, named) => do
    let requires ← p.guard.mapM fun (condition, text) =>
      return ({ prop := ← proposition condition, text } : Requires)
    return ({ name := named.name, ty := named.ty, requires } : FunctionParam)
  let returns ← ty d.sigTy
  let body ← match d.body with
    | .value e mark => marked mark (← expr e)
    | .steps checks result => steps checks result
    | .cases _ scrutinee arms =>
      let value ← expr scrutinee
      let type ← ty scrutinee.ty
      let branches ← arms.toList.mapM fun arm => do
        let binder ← arm.pattern.binder.mapM bind
        let body ← marked arm.mark (← expr arm.body)
        return (⟨arm.pattern.ctor, binder, body⟩ : Branch Expr)
      pure (.«match» value type branches)
  d.mark.forM useBasis
  return { name := d.name, summary := d.summary, params, uses := [], returns, body, basis := d.mark }
where
  steps (checks : Array Core.Check) (result : Core.Expr) : M Expr := do
    let okTy ← ty d.ok
    let errTy ← ty (d.failure.getD d.ok)
    let parts ← checks.toList.mapM fun c => do
      let (cond, swapped) ← match c.cond, c.negated && c.mark.isNone with
        | .not _ inner, true => pure (← expr inner, true)
        | cond, _ => pure (← marked c.mark (← expr cond), false)
      let failure ← expr c.failure
      let event ← c.record.mapM expr
      let failed := match d.records, event with
        | some r, some event => Expr.recorded failure event okTy errTy r
        | some r, none => .failed failure okTy errTy r
        | none, _ => .err failure okTy errTy
      return (cond, swapped, failed)
    let value ← expr result
    let done := match d.records with
      | some r => Expr.outcomeOk value okTy errTy r
      | none => .ok value okTy errTy
    return parts.foldr (init := done) fun (cond, swapped, failed) rest =>
      if swapped then .«if» cond failed rest else .«if» cond rest failed

private def transition (d : Core.TransitionDecl) : M Transition := do
  start d.name d.usesExternals
  needsWorld
  let params ← d.params.toList.mapM param
  let binds ← d.binds.toList.mapM binding
  let steps ← d.body.toList.mapM stmt
  return {
    name := d.name, params, binds, steps, additional := ← d.hookTy.mapM ty,
    usesHistory := d.usesHistory, uses := [] }

private def action (d : Core.ActionDecl) : M Action := do
  start d.name d.usesExternals
  needsWorld
  let binds ← d.binds.toList.mapM binding
  let steps ← d.body.toList.mapM stmt
  return {
    name := d.name, summary := d.summary, attacker := d.attacker, binds, steps,
    usesHistory := d.usesHistory, uses := [],
    response := d.response.map .withoutResponse }

private def typeShape : Core.TypeShape → M TypeShape
  | .identifier => return .identifier
  | .text charset length uri => do
    if let some (min, max) := length then
      unless min ≤ maxInt && max ≤ maxInt do
        reject s!"has a length bound that is larger than {maxInt}"
    let charset := charset.map fun
      | .ascii => Charset.ascii
      | .base64url => .base64url
      | .unreserved => .unreserved
      | .text => .text
      | .multilineText => .multilineText
    return .text charset (length.map fun (min, max) => { min, max }) uri
  | .enum cases => return .enum cases
  | .union cases =>
    return .union (← cases.mapM fun (name, payload) =>
      return { name, payload := ← payload.mapM ty })
  | .record fields =>
    return .record (← fields.mapM fun (name, t) => return { name, ty := ← ty t })
  | .duration => return .duration

private def level : Core.Level → Level
  | .must => .must
  | .mustNot => .mustNot
  | .required => .required
  | .shall => .shall
  | .shallNot => .shallNot
  | .should => .should
  | .shouldNot => .shouldNot
  | .recommended => .recommended
  | .notRecommended => .notRecommended
  | .may => .may
  | .optional => .optional
  | .none => .none

private def requiredBasis (basis : Option String) (what : String) : M String := do
  let some id := basis
    | reject s!"is {what} without a basis"
      return ""
  useBasis id
  return id

private def declaredRequirement (id : String) : M Unit := do
  unless (← read).requirements.contains id do
    reject s!"refers to the requirement ID {id}, which has no requirement declaration"

private def source (m : Model) : Core.Source → M Model
  | .actor a => return { m with actors := m.actors ++ [{ name := a.name, title := a.title }] }
  | .document d =>
    return { m with documents := m.documents ++ [{
      id := d.id, title := d.title, version := d.version, date := d.date, url := d.url,
      status := match d.status with
        | .standard => .standard
        | .draft => .draft,
      keywords := d.keywords.map fun k => { «section» := k.section, statement := k.statement } }] }
  | .requirement r =>
    return { m with requirements := m.requirements ++ [{
      id := r.id, title := r.title, document := r.document, «section» := r.section,
      level := level r.level, under := r.under,
      subject := match r.subject with
        | .unspecified => .unspecified
        | .actor name => .actor name,
      condition := r.condition, quote := r.quote, verified := r.verified }] }
  | .designDecision d => do
    start d.id
    d.relates.forM declaredRequirement
    return { m with designDecisions := m.designDecisions ++ [{
      id := d.id, summary := d.summary, reason := d.reason, relates := d.relates }] }

private def declaration (m : Model) : Core.Decl → M Model
  | .rule d => return { m with functions := m.functions ++ [← function d] }
  | .transition d => return { m with transitions := m.transitions ++ [← transition d] }
  | .action d => return { m with actions := m.actions ++ [← action d] }
  | .invariant _ name mark formula _ externals => do
    start name externals
    needsWorld
    useBasis mark
    let formula ← expr formula
    return { m with invariants := m.invariants ++
      [{ name, basis := mark, formula, «when» := none, failsUnder := [] }] }
  | .claim _ title proved overState vars premise conclusion externals => do
    start s!"claim \"{title}\"" externals
    if overState then needsWorld
    let variables ← vars.toList.mapM param
    let premise ← proposition premise
    let conclusion ← proposition conclusion
    let proof := if proved then ClaimProof.external else .pending
    return { m with claims := m.claims ++ [{ title, proof, variables, premise, conclusion }] }
  | .event name fields maker => do
    start name
    if (← read).types.contains name then reject "is both a type and an event"
    let fields ← fields.mapM fun (f, t) => return ({ name := f, ty := ← ty t } : Param)
    return { m with events := m.events ++ [{ name, fields, maker }] }
  | .history events _ => return { m with history := m.history ++ events }
  | .group name variables => do
    start name
    needsWorld
    return { m with groups := m.groups ++ [{ name, «variables» := variables }] }
  | .on _ event binder body unchanged externals => do
    start s!"on {event}" externals
    needsWorld
    let binder ← bind binder
    let steps ← body.toList.mapM stmt
    return { m with applications := m.applications ++ [{ event, binder, steps, unchanged }] }
  | .typeDecl d => do
    start d.name
    d.basis.forM useBasis
    let shape ← typeShape d.shape
    let missing ← missing (.named d.name)
    return { m with types := m.types ++ [{ name := d.name, shape, missing, basis := d.basis }] }
  | .valueDecl d => do
    start d.name
    let type ← ty d.ty
    let value ← expr d.value
    if d.choices then
      d.basis.forM useBasis
      return { m with choices := m.choices ++
        [{ name := d.name, ty := type, value, basis := d.basis }] }
    let basis ← requiredBasis d.basis "a constant"
    return { m with constants := m.constants ++ [{ name := d.name, ty := type, value, basis }] }
  | .state _ vars => do
    let lowered ← vars.toList.mapM fun v => do
      start v.name
      return ({ name := v.name, ty := ← ty v.ty, initial := ← expr v.initial } : StateVar)
    return { m with state := m.state ++ lowered }
  | .source s => source m s
  | .external d => do
    start d.name
    let params ← d.params.toList.mapM param
    let returns ← ty d.returns
    let basis ← requiredBasis d.basis "an external function"
    return { m with externals := m.externals ++
      [{ name := d.name, summary := d.summary, params, returns, basis }] }

private def basisOf (id : String) (declared : Json) : M Basis := do
  start s!"basis {id}"
  let items : Except String (String × List BasisItem) := do
    let title ← declared.getObjValAs? String "title"
    let items ← declared.getObjValAs? (Array Json) "basis"
    let items ← items.toList.mapM fun item =>
      (Decode.basisItem "$" item).mapError toString
    return (title, items)
  match items with
  | .error e =>
    reject s!"cannot be read: {e}"
    return { id, title := "", items := [] }
  | .ok (title, items) =>
    for item in items do
      match item with
      | .requirement requirement _ => declaredRequirement requirement
      | .decision decision =>
        unless (← read).designDecisions.contains decision do
          reject s!"refers to the design decision ID {decision}, which has no design_decision declaration"
    return { id, title, items }

def model (bases : List (String × Json)) (decls : Array Core.Decl) : Except String Model :=
  let bases := bases.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  let index := decls.foldl Index.add { bases := .ofList (bases.map (·.1)) }
  let build : M Model := do
    let m ← decls.foldlM declaration {}
    return { m with bases := ← bases.mapM fun (id, declared) => basisOf id declared }
  let (m, s) := (build.run index).run {}
  if !s.problems.isEmpty then
    .error s!"the intermediate representation cannot express these declarations:\n{"\n".intercalate s.problems.toList}"
  else if !s.missingBases.isEmpty then
    .error s!"no basis is declared for: {", ".intercalate s.missingBases.toList}"
  else .ok m

private def defect (what : String) : String :=
  s!"internal error in saniwa, not an error in your model: {what}"

def serialize (m : Model) : Except String String :=
  let text := render m
  match parse text with
  | .error e => .error (defect s!"the written model cannot be read back: {e}")
  | .ok back =>
    if back != m then .error (defect "the written model reads back as a different model")
    else match validate m with
      | [] => .ok text
      | issues =>
        .error (defect s!"the model fails the reference check:\n{"\n".intercalate (issues.map toString)}")

end Saniwa.Ir.Lower
