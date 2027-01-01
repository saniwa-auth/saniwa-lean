import Saniwa.Env
import Saniwa.Events
open Lean Elab Command

namespace Saniwa.Emit

private def preId : Ident := mkIdent (Name.mkSimple "pre state")
private def postId : Ident := mkIdent (Name.mkSimple "post state")
private def hookId : Ident := mkIdent (Name.mkSimple "added updates")
private def logId : Ident := mkIdent (Name.mkSimple "event history")

private def worldTy : Term := mkCIdent (Env.modelName "World")
private def historyTy : Term := mkCIdent (Env.subjectName "History")

private def localId (name : String) : Ident := mkIdent (Name.mkSimple name)

private def sourceId (b : Core.Binder) : Ident := mkIdentFrom b.ref (Name.mkSimple b.name)

private partial def tyTerm (rawFor : Option String) : Ty → CommandElabM Term
  | .bool => return mkCIdent ``Bool
  | .int => return mkCIdent ``Int
  | .named n => return mkCIdent (Env.typeName (← getEnv) n rawFor)
  | .outcome o e r _ => do
    `($(mkCIdent ``Saniwa.Model.Outcome) $(← tyTerm rawFor e) $(← tyTerm rawFor o)
      $(← tyTerm rawFor (.named r)))
  | .option i => do `(Option $(← tyTerm rawFor i))
  | .set e => do `($(mkCIdent ``Saniwa.Model.Set) $(← tyTerm rawFor e))
  | .map k v => do `($(mkCIdent ``Saniwa.Model.Map) $(← tyTerm rawFor k) $(← tyTerm rawFor v))
  | .result o e => do `(Except $(← tyTerm rawFor e) $(← tyTerm rawFor o))

private def hookTyTerm (ty : Ty) : CommandElabM Term := do
  `($(← tyTerm none ty) → $worldTy → $worldTy → Option $worldTy)

private structure Ctx where
  declRef : Syntax
  rawFor : Option String := none
  dependent : Bool := false
  history : Bool := false
  total : Bool := false

private structure Facts where
  facts : List String := []
  fresh : Nat := 0

private abbrev M := ReaderT Ctx (StateT Facts CommandElabM)

private def run {α : Type} (ctx : Ctx) (x : M α) (facts : List String := []) : CommandElabM α :=
  return (← (x.run ctx).run { facts }).1

private def withFact {α : Type} (fact : String) (x : M α) : M α := do
  let old := (← get).facts
  modify fun s => { s with facts := old ++ [fact] }
  let a ← x
  modify fun s => { s with facts := old }
  return a

private def factName : M Ident :=
  modifyGet fun s => (mkIdent (Name.mkSimple s!"fact {s.fresh}"), { s with fresh := s.fresh + 1 })

private def branch (cond yes no : Term) : M Term := do
  let h ← factName
  if (← read).dependent then `(if $h:ident : $cond then $yes else $no)
  else `(if $cond then $yes else $no)

private def matchOn (h : Ident) (scrutinee : Term)
    (alts : Array (TSyntax ``Lean.Parser.Term.matchAlt)) : M Term := do
  if (← read).dependent then `(match $h:ident : $scrutinee:term with $alts:matchAlt*)
  else `(match $scrutinee:term with $alts:matchAlt*)

private def stateRead (name : String) : M Term := do
  withRef (← read).declRef
    `($(mkCIdent ((Env.modelName "World").str name)) $preId)

private def renameIn (text : String) (names : List (String × String)) : String :=
  let inName (c : Char) := c.isAlphanum || c == '_' || c == '.'
  let replace (word : String) :=
    match names.find? fun (p, _) => word == p || word.startsWith (p ++ ".") with
    | some (p, a) => a ++ (word.drop p.length).toString
    | none => word
  let (out, word) := text.toList.foldl (init := ("", "")) fun (out, word) c =>
    if inName c then (out, word.push c) else (out ++ replace word ++ c.toString, "")
  out ++ replace word

private def obligation (head : Syntax) (name param condition : String) (params : List String)
    (args : Array Core.Expr) : M Term := do
  let facts := (← get).facts
  let passed := params.zip (args.toList.map (Env.srcText ·.info.outer))
  let needed := renameIn condition passed
  let known := if facts.isEmpty then "  (none)"
    else "\n".intercalate (facts.map (s!"  - {·}"))
  let here := if needed == condition then "" else s!"This call must establish {needed}.\n"
  let message := s!"{name} requires {condition} for parameter {param}, but this is not established at this position.\n{here}Conditions known at this position:\n{known}\nTo fix: write \"require {needed} else <failure value>\" before the call, or call {name} inside a match or if branch where {needed} holds."
  withRef head `(saniwa_obligation% $(Syntax.mkStrLit message))

private partial def expr (e : Core.Expr) : M Term := withRef e.ref do
  let env ← getEnv
  match e with
  | .var _ b => return ⟨(localId b.name).raw⟩
  | .state _ name => stateRead name
  | .happened _ event =>
    let field := mkCIdent ((Env.subjectName "History").str event)
    withRef (← read).declRef `($field $logId)
  | .extern i fn args =>
    if i.ref.isIdent && args.isEmpty then return mkCIdentFrom i.ref (Env.modelName fn)
    let head := mkCIdentFrom i.head (Env.modelName fn)
    let terms ← args.mapM expr
    `($head $terms*)
  | .call i rule args =>
    let some callee := Env.ruleOf env rule | throwError "internal error: unknown rule {rule}"
    let mut terms ← args.mapM expr
    let params := callee.params.toList.map (·.binder.name)
    for p in callee.params do
      if let some (_, condition) := p.guard then
        terms := terms.push (← obligation i.head rule p.binder.name condition params args)
    let head := mkCIdentFrom i.head (Env.subjectName rule)
    `($head $terms*)
  | .bool _ value => if value then `(true) else `(false)
  | .none _ => `(none)
  | .some _ v => `(some $(← expr v))
  | .ctor i type name payload =>
    let head := mkCIdentFrom i.head (Env.modelName type ++ Name.mkSimple name)
    match payload with
    | .none => return head
    | .some p => `($head $(← expr p))
  | .record i type fields =>
    let ids : Array Ident := fields.map fun (_, id, _) => ⟨id⟩
    let terms ← fields.mapM fun (_, _, v) => expr v
    let ty := mkCIdentFrom i.head (Env.typeName env type (← read).rawFor)
    `(({ $[$ids:ident := $terms],* } : $ty))
  | .update _ target _ fieldRef value =>
    let field : Ident := ⟨fieldRef⟩
    let t ← expr target
    let v ← expr value
    `({ $t with $field:ident := $v })
  | .field i target name =>
    let t ← expr target
    let .named n := target.ty | throwError "internal error: field of a value without fields"
    let field := Env.typeName env n (← read).rawFor ++ Name.mkSimple name
    `($(mkCIdentFrom i.ref field) $t)
  | .mapGet _ m k =>
    `($(mkCIdent ``Saniwa.Model.Map.get!) $(← expr m) $(← expr k))
  | .mapPut _ m k v =>
    `($(mkCIdent ``Saniwa.Model.Map.put) $(← expr m) $(← expr k) $(← expr v))
  | .mapKeys _ m => `($(mkCIdent ``Saniwa.Model.Map.keys) $(← expr m))
  | .contains _ s x => `($(mkCIdent ``Saniwa.Model.Set.contains) $(← expr s) $(← expr x))
  | .not _ a => `((!$(← expr a)))
  | .and _ a b => `(($(← expr a) && $(← expr b)))
  | .implies _ a b => `((!$(← expr a) || $(← expr b)))
  | .eq _ a b => `(decide ($(← expr a) = $(← expr b)))
  | .lt _ a b => `(decide ($(← expr a) < $(← expr b)))
  | .add _ a b _ => `($(← expr a) + $(← expr b))
  | .forAll _ b set body =>
    let s ← expr set
    let inner ← expr body
    let bound := sourceId b
    `($(mkCIdent ``Saniwa.Model.Set.all) $s (fun $bound => $inner))
  | .isSome _ scrutinee b body =>
    let a ← expr scrutinee
    let h ← factName
    let inner ← withFact s!"{Env.srcText scrutinee.info.outer} = Some({b.name})" <| expr body
    let bound := sourceId b
    if (← read).dependent then
      `((match $h:ident : $a:term with | some $bound => $inner | none => false))
    else `((match $a:term with | some $bound => $inner | none => false))
  | .ite _ c _ a b =>
    let cond ← expr c
    let h ← factName
    let text := Env.srcText c.info.outer
    let yes ← withFact text <| expr a
    let no ← withFact s!"not ({text})" <| expr b
    if (← read).dependent then `(if $h:ident : $cond then $yes else $no)
    else `(if $cond then $yes else $no)
  | .ok _ v => `(Except.ok $(← expr v))
  | .error _ v => `(Except.error $(← expr v))
  | .raw i name target =>
    match target with
    | .none => return ⟨i.ref⟩
    | .some t => `($(← expr t).$(localId name):ident)

private partial def prop : Core.Prop' → M Term
  | .not ref a => withRef ref do `((¬ $(← prop a)))
  | .and ref a b => withRef ref do `(($(← prop a) ∧ $(← prop b)))
  | .eq ref a b => withRef ref do `($(← expr a) = $(← expr b))
  | .lt ref a b => withRef ref do `($(← expr a) < $(← expr b))
  | .isError ref a => withRef ref do `((∃ e, $(← expr a) = Except.error e))
  | .isDisabled ref name args => withRef ref do
    let some t := Env.transitionOf (← getEnv) name
      | throwError "internal error: unknown transition {name}"
    let hook ← t.hookTy.mapM fun ty => (hookTyTerm ty : CommandElabM Term)
    let mut terms ← args.mapM expr
    if hook.isSome then terms := terms.push ⟨hookId.raw⟩
    terms := terms.push ⟨preId.raw⟩
    if t.usesHistory then terms := terms.push ⟨logId.raw⟩
    let fn := mkCIdent (Env.subjectName name)
    let mut body ← `($fn $terms* = none)
    if t.usesHistory then body ← `((∀ ($logId : $historyTy), $body))
    if let some ty := hook then body ← `((∀ ($hookId : $ty), $body))
    return body
  | .holds ref a => withRef ref do `($(← expr a) = true)

private def finished : M Term := do
  let post : Term := ⟨postId.raw⟩
  let ctx ← read
  if ctx.total then return post
  else if ctx.history then `(some ($post, $logId))
  else `(some $post)

private def update (var : String) (value rest : Term) : M Term := do
  let previous : Term := ⟨postId.raw⟩
  let field := localId var
  `(let $postId : $worldTy := { $previous with $field:ident := $value }
    $rest)

private def statePattern (ty : Ty) (p : Core.Pattern) : M Term := do
  let value := p.binder.map fun b => localId b.name
  let errorCtor (e : String) : Ident := mkCIdent (Env.modelName e ++ Name.mkSimple p.ctor)
  let outcome (n : Name) : Ident := mkCIdent (`Saniwa.Model.Outcome ++ n)
  match ty with
  | .result _ errTy =>
    if p.ctor == "ok" then
      let some v := value | throwError "internal error: missing binder"
      `(Except.ok $v)
    else
      let .named e := errTy | throwError "internal error: unknown case shape"
      match value with
      | some v => `(Except.error ($(errorCtor e):ident $v))
      | none => `(Except.error $(errorCtor e):ident)
  | .outcome _ (.named e) .. =>
    if p.ctor == "ok" then
      let some v := value | throwError "internal error: missing binder"
      `($(outcome `ok) $v)
    else match value with
      | some v => `($(outcome `recorded) $(errorCtor e):ident $v)
      | none => `($(outcome `failed) $(errorCtor e):ident)
  | .option _ =>
    match value with
    | some v => `(some $v)
    | none => `(none)
  | .named n =>
    let ctor := mkCIdent (Env.modelName n ++ Name.mkSimple p.ctor)
    match value with
    | some v => `($ctor:ident $v)
    | none => if p.wildcard then `($ctor:ident _) else pure ⟨ctor.raw⟩
  | _ => throwError "internal error: unknown case shape"

private def sourceOrder (arms : Array (Core.Pattern × Array Core.Stmt)) : List Nat :=
  let pos (i : Nat) := ((arms[i]!).1.ref.getPos?.map (·.byteIdx)).getD 0
  (List.range arms.size).mergeSort fun i j => pos i ≤ pos j

private partial def stmts : List Core.Stmt → M Term
  | [] => finished
  | s :: rest => withRef s.ref do
    let env ← getEnv
    match s with
    | .require _ cond =>
      let c ← expr cond
      let next ← withFact (Env.srcText cond.info.outer) <| stmts rest
      branch c next (← `(none))
    | .write _ var _ (.assign value) =>
      let v ← expr value
      let next ← stmts rest
      update var v next
    | .write _ var _ (.put key value) =>
      let k ← expr key
      let v ← expr value
      let next ← stmts rest
      let put ← `($(mkCIdent ``Saniwa.Model.Map.put) $(← stateRead var) $k $v)
      update var put next
    | .write _ var _ (.insert item when_) =>
      let x ← expr item
      let cond ← when_.mapM expr
      let next ← stmts rest
      let previous ← stateRead var
      let added ← `($(mkCIdent ``Saniwa.Model.Set.insert) $previous $x)
      let value ← match cond with
        | some c => `(if $c then $added else $previous)
        | none => pure added
      update var value next
    | .also _ arg =>
      let a ← expr arg
      let next ← stmts rest
      `(match $hookId:ident $a $preId $postId with
        | some $postId => $next
        | none => none)
    | .disabled _ => `(none)
    | .apply _ event value =>
      let v ← expr value
      let history : Term := ⟨logId.raw⟩
      let field := localId event
      let listed := mkCIdent ((Env.subjectName "History").str event)
      let added ← `($(mkCIdent ``Saniwa.Model.Set.insert) ($listed $history) $v)
      let applied ← `($(mkCIdent ((Env.subjectName event).str "apply")) $v $preId)
      let logged ← `({ $history with $field:ident := $added })
      `(some ($applied, $logged))
    | .cases _ scrutinee arms =>
      let scrut ← expr scrutinee
      let mut bodies : Array Term := Array.replicate arms.size ⟨Syntax.missing⟩
      for i in sourceOrder arms do
        let (p, body) := arms[i]!
        let fact := s!"{Env.srcText scrutinee.info.outer} = {p.ctor}" ++
          ((p.binder.map (" " ++ ·.name)).getD "")
        bodies := bodies.set! i (← withFact fact <| stmts body.toList)
      let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for (p, _) in arms, body in bodies do
        let pattern ← statePattern scrutinee.ty p
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pattern:term => $body))
      if scrutinee.ty matches .outcome .. then
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
      matchOn (← factName) scrut alts
    | .run ref name args extra =>
      let some callee := Env.transitionOf env name
        | throwError "internal error: unknown transition {name}"
      let mut terms ← args.mapM expr
      if callee.hookTy.isSome then
        let (binder, body) := (extra.map fun (b, body) => (b.name, body.toList)).getD ("unused", [])
        let inner ← withReader (fun c => { c with history := false, total := false }) <| stmts body
        let bound := localId binder
        terms := terms.push (← `(fun $bound $preId $postId => $inner))
      terms := terms.push ⟨preId.raw⟩
      if callee.usesHistory then terms := terms.push ⟨logId.raw⟩
      let head := mkCIdentFrom (Core.Stmt.runName ref) (Env.subjectName name)
      let call ← `($head $terms*)
      if (← read).history && !callee.usesHistory then
        `(match $call:term with
          | some p => some (p, $logId)
          | none => none)
      else return call

private def binding : List Core.Bind → M Term → M Term
  | [], body => body
  | .let_ b value :: rest, body => do
    let v ← expr value
    let next ← binding rest body
    let bound := localId b.name
    `(let $bound := $v
      $next)
  | .letKey b map key :: rest, body => do
    let m ← expr map
    let k ← expr key
    let next ← binding rest body
    let bound := localId b.name
    let found ← `($(mkCIdent ``Saniwa.Model.Map.get?) $m $k)
    `(match $found:term with
      | some $bound => $next
      | none => none)
  | .pick b from_ _ :: rest, body => do
    let s ← expr from_
    let next ← binding rest body
    let bound := localId b.name
    `(if $(mkCIdent ``Saniwa.Model.Set.contains) $s $bound then $next else none)

private partial def steps (records : Bool) (result : Core.Expr) : List Core.Check → M Term
  | [] => do
    let v ← expr result
    if records then `($(mkCIdent ``Saniwa.Model.Outcome.ok) $v)
    else `(Except.ok $v)
  | c :: rest => withRef c.ref do
    let swapped := c.mark.isNone && c.negated
    let cond ← if swapped then
        let .not _ inner := c.cond | throwError "internal error: missing negation"
        expr inner
      else expr c.cond
    let failure ← expr c.failure
    let event ← c.record.mapM expr
    let failed ← match records, event with
      | true, some ev => `($(mkCIdent ``Saniwa.Model.Outcome.recorded) $failure $ev)
      | true, none => `($(mkCIdent ``Saniwa.Model.Outcome.failed) $failure)
      | false, _ => `(Except.error $failure)
    let h ← factName
    let next ← withFact (Env.srcText c.cond.info.outer) <| steps records result rest
    let (yes, no) := if swapped then (failed, next) else (next, failed)
    if (← read).dependent then `(if $h:ident : $cond then $yes else $no)
    else `(if $cond then $yes else $no)

private def ruleBody (d : Core.RuleDecl) : M Term := do
  match d.body with
  | .value e _ => expr e
  | .steps checks result => steps d.records.isSome result checks.toList
  | .cases ref scrutinee arms => withRef ref do
    let scrut ← expr scrutinee
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for arm in arms do
      let p := arm.pattern
      let body ← withFact s!"{Env.srcText scrutinee.info.outer} = {p.text}" <| expr arm.body
      let name ← match scrutinee.ty with
        | .option _ => pure (if p.ctor == "Some" then ``Option.some else ``Option.none)
        | .named n => pure (Env.modelName n ++ Name.mkSimple p.ctor)
        | _ => throwError "internal error: unknown case shape"
      let ctor := mkCIdentFrom p.ref name
      let pattern : Term ← match p.binder with
        -- A binder with its source position triggers a false unused-variable warning.
        | some b => `($ctor:ident $(sourceId b))
        | none => if p.wildcard then `($ctor:ident _) else pure ⟨ctor.raw⟩
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pattern:term => $body))
    matchOn (← factName) scrut alts

private def defineChecked (name : Name) (cmd : Syntax) : CommandElabM Bool := do
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand cmd)
  return match (← getEnv).find? name with
    | some i => !(i.value?.map (·.hasSorry)).getD true
    | none => false

private def declIdent (ref : Syntax) (name : String) : Ident :=
  mkIdentFrom (Env.nameIdent ref) (`_root_ ++ Env.subjectName name) (canonical := true)

private def callsGuarded (env : Environment) (d : Core.Decl) : Bool :=
  d.calls.any fun n => ((Env.ruleOf env n).map (·.guarded)).getD false

private def ruleDecl (d : Core.RuleDecl) : CommandElabM Bool := withRef d.ref do
  let env ← getEnv
  let made := Env.eventsMadeBy env d.name
  let rawFor := if made.isEmpty then none else some d.name
  let ctx : Ctx := { declRef := d.ref, rawFor }
  let ids : Array Ident := d.params.map fun p => localId p.binder.name
  let types ← d.params.mapM fun p => tyTerm rawFor p.binder.ty
  let guarded := d.params.filterMap fun p => p.guard.map fun g => (p.binder.name, g)
  let guardTys ← run ctx <| guarded.mapM fun (_, condition, _) => prop condition
  let proofIds : Array Ident := guarded.map fun (p, _) => localId s!"{p} condition"
  let allIds := ids ++ proofIds
  let allTypes := types ++ guardTys
  let okTerm ← tyTerm rawFor d.ok
  let errTerm ← d.failure.mapM (tyTerm rawFor)
  let retTerm ← match errTerm, d.records with
    | some err, some r =>
      `($(mkCIdent ``Saniwa.Model.Outcome) $err $okTerm $(← tyTerm rawFor (.named r)))
    | some err, none => `(Except $err $okTerm)
    | none, _ => pure okTerm
  let facts := guarded.toList.map fun (p, _, c) => s!"{c} (condition on parameter {p})"
  let dependent := d.guarded || callsGuarded env (.rule d)
  let term ← run { ctx with dependent } (ruleBody d) facts
  let full := Env.subjectName d.name
  let target := if made.isEmpty then full else .str full "raw"
  let cmd ← `(command| def $(publicIdent target):ident $[($allIds : $allTypes)]* : $retTerm := $term)
  unless ← defineChecked target cmd do return false
  if made.isEmpty then return true
  let produces (e : String) := d.ok == .named e || d.ok == .option (.named e)
  let okEvent := made.findSome? fun e => if produces e.name then some e.name else none
  let recordedEvent := d.records.filter fun r => made.any (·.name == r)
  let shape : Shape := match d.records, d.failure, d.ok with
    | some _, _, _ => .outcome okEvent.isSome recordedEvent
    | none, some _, _ => .except
    | none, none, .option _ => .option
    | none, none, _ => .direct
  let optionalOk := okEvent.isSome && d.ok matches .option _
  let raw : RawRule := ⟨d.name, allIds, allTypes, shape, okEvent, errTerm, optionalOk⟩
  for e in made do
    unless ← sealEventWith (tyTerm none) raw e.name e.fields (d.records == some e.name) do
      return false
  let okPublic ← tyTerm none d.ok
  let publicRet ← match d.records, errTerm with
    | some r, some err =>
      `($(mkCIdent ``Saniwa.Model.Outcome) $err $okPublic $(← tyTerm none (.named r)))
    | none, some err => `(Except $err $okPublic)
    | _, _ => pure okPublic
  unless ← wrapRule raw publicRet do return false
  givesLemma raw
  return true

private def transitionDecl (d : Core.TransitionDecl) : CommandElabM Bool := withRef d.ref do
  let ctx : Ctx := {
    declRef := d.ref, history := d.usesHistory,
    dependent := callsGuarded (← getEnv) (.transition d) }
  let term ← run ctx <| binding d.binds.toList (stmts d.body.toList)
  let mut ids : Array Ident := d.params.map fun p => localId p.name
  let mut tys ← d.params.mapM fun p => tyTerm none p.ty
  if let some ty := d.hookTy then
    ids := ids.push hookId
    tys := tys.push (← hookTyTerm ty)
  let post : Term := ⟨preId.raw⟩
  let cmd ← if d.usesHistory then
      `(command| def $(declIdent d.ref d.name):ident $[($ids : $tys)]* ($preId : $worldTy)
          ($logId : $historyTy) : Option ($worldTy × $historyTy) :=
          let $postId : $worldTy := $post
          $term)
    else
      `(command| def $(declIdent d.ref d.name):ident $[($ids : $tys)]* ($preId : $worldTy) :
          Option $worldTy :=
          let $postId : $worldTy := $post
          $term)
  defineChecked (Env.subjectName d.name) cmd

private def actionDecl (d : Core.ActionDecl) : CommandElabM Bool := withRef d.ref do
  let ctx : Ctx := { declRef := d.ref, history := d.usesHistory }
  let term ← run ctx <| binding d.binds.toList (stmts d.body.toList)
  let picked := d.binds.filterMap fun
    | .pick b .. => some b
    | _ => none
  let ids : Array Ident := picked.map fun b => localId b.name
  let tys ← picked.mapM fun b => tyTerm none b.ty
  let post : Term := ⟨preId.raw⟩
  let cmd ← if d.usesHistory then
      `(command| def $(declIdent d.ref d.name):ident $[($ids : $tys)]* ($preId : $worldTy)
          ($logId : $historyTy) : Option ($worldTy × $historyTy) :=
          let $postId : $worldTy := $post
          $term)
    else
      `(command| def $(declIdent d.ref d.name):ident $[($ids : $tys)]* ($preId : $worldTy) :
          Option $worldTy :=
          let $postId : $worldTy := $post
          $term)
  defineChecked (Env.subjectName d.name) cmd

private def invariantDecl (ref : Syntax) (name : String) (formula : Core.Expr)
    (usesHistory : Bool) : CommandElabM Bool := withRef ref do
  let term ← run { declRef := ref } (expr formula)
  let cmd ← if usesHistory then
      `(command| def $(declIdent ref name):ident ($preId : $worldTy) ($logId : $historyTy) : Bool :=
          $term)
    else `(command| def $(declIdent ref name):ident ($preId : $worldTy) : Bool := $term)
  defineChecked (Env.subjectName name) cmd

private def claimDecl (ref : Syntax) (title : String) (overState : Bool) (vars : Array Core.Binder)
    (premise conclusion : Core.Prop') : CommandElabM Bool := withRef ref do
  let statement ← run { declRef := ref } do
    let p ← prop premise
    let q ← prop conclusion
    let mut body ← `($p → $q)
    for b in vars.reverse do
      let ty ← (tyTerm none b.ty : CommandElabM Term)
      body ← `(∀ ($(localId b.name) : $ty), $body)
    if overState then body ← `(∀ ($preId : $worldTy), $body)
    pure body
  let full : Name := .str `Claim title
  let name := mkIdentFrom ref[1] (`_root_ ++ full) (canonical := true)
  let cmd ← `(command| def $name:ident : Prop := $statement)
  defineChecked full cmd

private def eventDecl (name : String) (fields : List (String × Ty)) : CommandElabM Bool := do
  let ids : Array Ident := fields.toArray.map fun (f, _) => localId f
  let types ← fields.toArray.mapM fun (_, t) => tyTerm none t
  let cmd ← `(command| structure $(publicIdent (Env.dataName name)):ident where
      $[($ids : $types)]*
    deriving DecidableEq, Inhabited)
  defineEventData name cmd

private def historyDecl (events : List String) : CommandElabM Bool := do
  let ids : Array Ident := events.toArray.map localId
  let types ← events.toArray.mapM fun n =>
    `($(mkCIdent ``Saniwa.Model.Set) $(mkCIdent (Env.subjectName n)))
  let full := Env.subjectName "History"
  elabCommand (← `(command| structure $(publicIdent full):ident where $[($ids : $types)]*))
  return (← getEnv).contains full

private def onDecl (ref : Syntax) (event : String) (binder : Core.Binder)
    (body : Array Core.Stmt) : CommandElabM Bool := withRef ref do
  let term ← run { declRef := ref, total := true } (stmts body.toList)
  let handler := (Env.subjectName event).str "apply"
  let param := localId binder.name
  let post : Term := ⟨preId.raw⟩
  let cmd ← `(command| def $(publicIdent handler):ident
      ($param : $(mkCIdent (Env.subjectName event))) ($preId : $worldTy) : $worldTy :=
      let $postId : $worldTy := $post
      $term)
  defineChecked handler cmd

def decl : Core.Decl → CommandElabM Bool
  | .rule d => ruleDecl d
  | .transition d => transitionDecl d
  | .action d => actionDecl d
  | .invariant ref name _ formula usesHistory => invariantDecl ref name formula usesHistory
  | .claim ref title _ overState vars premise conclusion =>
    claimDecl ref title overState vars premise conclusion
  | .event name fields _ => eventDecl name fields
  | .history events => historyDecl events
  | .group .. => return true
  | .on ref event binder body _ => onDecl ref event binder body

end Saniwa.Emit
