import Saniwa.Emit.Expr
open Lean Elab Command

namespace Saniwa.Emit

def finished : M Term := do
  let post : Term := ⟨postId.raw⟩
  let ctx ← read
  if ctx.total then return post
  else if ctx.history then `(some ($post, $logId))
  else `(some $post)

def update (var : String) (value rest : Term) : M Term := do
  let previous : Term := ⟨postId.raw⟩
  let field := localId var
  `(let $postId : $worldTy := { $previous with $field:ident := $value }
    $rest)

def statePattern (ty : Ty) (p : Core.Pattern) : M Term := do
  let value ← p.binder.mapM fun b => (varId b.name : CommandElabM Ident)
  let errorCtor (e : String) : Ident := mkCIdent (Env.modelName e ++ Name.mkSimple p.ctor)
  let outcome (n : Name) : Ident := mkCIdent (`Saniwa.Model.Outcome ++ n)
  match ty with
  | .result _ errTy =>
    if p.ctor == "ok" then
      let some v := value | throwError "internal error: missing binder"
      `(Except.ok $v)
    else if p.ctor == "error" then
      let some v := value | throwError "internal error: missing binder"
      `(Except.error $v)
    else
      let .named e := errTy | throwError "internal error: unknown case shape"
      match value with
      | some v => `(Except.error ($(errorCtor e):ident $v))
      | none => `(Except.error $(errorCtor e):ident)
  | .outcome _ (.named e) _ recorded =>
    if p.ctor == "ok" then
      let some v := value | throwError "internal error: missing binder"
      `($(outcome `ok) $v)
    else match value with
      | some v =>
        if recorded.contains p.ctor then `($(outcome `recorded) $(errorCtor e):ident $v)
        else `($(outcome `failed) ($(errorCtor e):ident $v))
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

def sourceOrder (arms : Array (Core.Pattern × Array Core.Stmt)) : List Nat :=
  let pos (i : Nat) := ((arms[i]!).1.ref.getPos?.map (·.byteIdx)).getD 0
  (List.range arms.size).mergeSort fun i j => pos i ≤ pos j

partial def stmts : List Core.Stmt → M Term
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
        let bound ← (varId binder : CommandElabM Ident)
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

def binding : List Core.Bind → M Term → M Term
  | [], body => body
  | .let_ b value :: rest, body => do
    let v ← expr value
    let next ← binding rest body
    let bound ← (varId b.name : CommandElabM Ident)
    `(let $bound := $v
      $next)
  | .letKey b map key :: rest, body => do
    let m ← expr map
    let k ← expr key
    let next ← binding rest body
    let bound ← (varId b.name : CommandElabM Ident)
    let found ← `($(mkCIdent ``Saniwa.Model.Map.get?) $m $k)
    if (← read).dependent then
      let alts := #[← `(Lean.Parser.Term.matchAltExpr| | some $bound => $next),
        ← `(Lean.Parser.Term.matchAltExpr| | none => none)]
      matchOn (← factName) found alts
    else
      `(match $found:term with
        | some $bound => $next
        | none => none)
  | .pick b from_ _ :: rest, body => do
    let s ← expr from_
    let next ← binding rest body
    let bound ← (varId b.name : CommandElabM Ident)
    `(if $(mkCIdent ``Saniwa.Model.Set.contains) $s $bound then $next else none)

partial def steps (records : Bool) (result : Core.Expr) : List Core.Check → M Term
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

def ruleBody (d : Core.RuleDecl) : M Term := do
  match d.body with
  | .value e _ => expr e
  | .steps checks result => steps d.records.isSome result checks.toList
  | .cases ref scrutinee arms => withRef ref do
    let scrut ← expr scrutinee
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for arm in arms do
      let p := arm.pattern
      let body ← withFact s!"{Env.srcText scrutinee.info.outer} = {p.text}" <| expr arm.body
      if let .result _ err := scrutinee.ty then
        let value : Option Term ← match p.binder with
          | some b => pure (some ⟨(← sourceId b).raw⟩)
          | none => if p.wildcard then some <$> `(_) else pure none
        let pattern ← resultPattern err p.ctor value
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pattern:term => $body))
        continue
      let name ← match scrutinee.ty with
        | .option _ => pure (if p.ctor == "Some" then ``Option.some else ``Option.none)
        | .named n => pure (Env.modelName n ++ Name.mkSimple p.ctor)
        | _ => throwError "internal error: unknown case shape"
      let ctor := mkCIdentFrom p.ref name
      let pattern : Term ← match p.binder with
        -- A binder with its source position triggers a false unused-variable warning.
        | some b => `($ctor:ident $(← sourceId b))
        | none => if p.wildcard then `($ctor:ident _) else pure ⟨ctor.raw⟩
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pattern:term => $body))
    matchOn (← factName) scrut alts

end Saniwa.Emit
