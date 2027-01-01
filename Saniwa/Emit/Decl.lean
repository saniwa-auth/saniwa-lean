import Saniwa.Emit.Stmt
import Saniwa.Events
open Lean Elab Command

namespace Saniwa.Emit

def defineChecked (name : Name) (cmd : Syntax) : CommandElabM Bool := do
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand cmd)
  return match (← getEnv).find? name with
    | some i => !(i.value?.map (·.hasSorry)).getD true
    | none => false

def declIdent (ref : Syntax) (name : String) : Ident :=
  mkIdentFrom (Env.nameIdent ref) (`_root_ ++ Env.subjectName name) (canonical := true)

def callsGuarded (env : Environment) (d : Core.Decl) : Bool :=
  d.calls.any fun n => ((Env.ruleOf env n).map (·.guarded)).getD false

partial def unsealed (own : List String) (ref : Syntax) (ty : Ty) (value : Term) :
    CommandElabM Term := do
  unless (Core.namedIn ty).any own.contains do return value
  let item ← `(item)
  let over (fn : Name) (inner : Ty) : CommandElabM Term := do
    let converted ← unsealed own ref inner item
    `($(mkCIdent fn) (fun item => $converted) $value)
  match ty with
  | .named n => `($(mkCIdent (.str (Env.subjectName n) "data")) $value)
  | .option i => over ``Option.map i
  | .set e => over ``Saniwa.Model.Set.map e
  | .map k v =>
    if (Core.namedIn k).any own.contains then
      throwErrorAt ref "a rule that creates an event cannot take a Map keyed by that event"
    over ``Saniwa.Model.Map.mapValues v
  | _ => return value

def ruleDecl (d : Core.RuleDecl) : CommandElabM Bool := withRef d.ref do
  let env ← getEnv
  let made := Env.eventsMadeBy env d.name
  let rawFor := if made.isEmpty then none else some d.name
  let ctx : Ctx := { declRef := d.ref, rawFor }
  let ids : Array Ident ← d.params.mapM fun p => varId p.binder.name
  let types ← d.params.mapM fun p => tyTerm rawFor p.binder.ty
  let publicTypes ← d.params.mapM fun p => tyTerm none p.binder.ty
  let own := made.map (·.name)
  let args : Array Term ← (d.params.zip ids).mapM fun (p, id) =>
    unsealed own p.binder.ref p.binder.ty ⟨id.raw⟩
  let converted := ((d.params.zip ids).zip (types.zip args)).filter fun ((p, _), _) =>
    (Core.namedIn p.binder.ty).any own.contains
  let guarded := d.params.filterMap fun p => p.guard.map fun g => (p.binder.name, g)
  let guardTys ← run ctx <| guarded.mapM fun (_, condition, _) => prop condition
  let proofIds : Array Ident := guarded.map fun (p, _) => localId s!"{p} condition"
  let publicGuardTys ← (guarded.zip guardTys).mapM fun ((_, condition, _), guardTy) => do
    let used := converted.filter fun ((p, _), _) => condition.exprs.any fun e =>
      e.subexprs.any fun
        | .var _ b => b.id == p.binder.id
        | _ => false
    used.foldrM (init := guardTy) fun ((_, id), (ty, arg)) body =>
      `((fun ($id : $ty) => $body) $arg)
  let allIds := ids ++ proofIds
  let allTypes := types ++ guardTys
  let allPublicTypes := publicTypes ++ publicGuardTys
  let allArgs : Array Term := args ++ proofIds.map fun i => ⟨i.raw⟩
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
  let insts ← instBinders d.usesExternals
  let cmd ← `(command| def $(publicIdent target):ident $insts:bracketedBinder*
      $[($allIds : $allTypes)]* : $retTerm := $term)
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
  let raw : RawRule :=
    ⟨d.name, allIds, allTypes, allPublicTypes, allArgs, shape, okEvent, errTerm, optionalOk, insts⟩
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

def transitionDecl (d : Core.TransitionDecl) : CommandElabM Bool := withRef d.ref do
  let ctx : Ctx := {
    declRef := d.ref, history := d.usesHistory,
    dependent := callsGuarded (← getEnv) (.transition d) }
  let term ← run ctx <| binding d.binds.toList (stmts d.body.toList)
  let mut ids : Array Ident ← d.params.mapM fun p => varId p.name
  let mut tys ← d.params.mapM fun p => tyTerm none p.ty
  if let some ty := d.hookTy then
    ids := ids.push hookId
    tys := tys.push (← hookTyTerm ty)
  let post : Term := ⟨preId.raw⟩
  let insts ← instBinders d.usesExternals
  let cmd ← if d.usesHistory then
      `(command| def $(declIdent d.ref d.name):ident $insts:bracketedBinder* $[($ids : $tys)]*
          ($preId : $worldTy) ($logId : $historyTy) : Option ($worldTy × $historyTy) :=
          let $postId : $worldTy := $post
          $term)
    else
      `(command| def $(declIdent d.ref d.name):ident $insts:bracketedBinder* $[($ids : $tys)]*
          ($preId : $worldTy) : Option $worldTy :=
          let $postId : $worldTy := $post
          $term)
  defineChecked (Env.subjectName d.name) cmd

def actionDecl (d : Core.ActionDecl) : CommandElabM Bool := withRef d.ref do
  let ctx : Ctx := { declRef := d.ref, history := d.usesHistory }
  let term ← run ctx <| binding d.binds.toList (stmts d.body.toList)
  let picked := d.binds.filterMap fun
    | .pick b .. => some b
    | _ => none
  let ids : Array Ident ← picked.mapM fun b => varId b.name
  let tys ← picked.mapM fun b => tyTerm none b.ty
  let post : Term := ⟨preId.raw⟩
  let insts ← instBinders d.usesExternals
  let cmd ← if d.usesHistory then
      `(command| def $(declIdent d.ref d.name):ident $insts:bracketedBinder* $[($ids : $tys)]*
          ($preId : $worldTy) ($logId : $historyTy) : Option ($worldTy × $historyTy) :=
          let $postId : $worldTy := $post
          $term)
    else
      `(command| def $(declIdent d.ref d.name):ident $insts:bracketedBinder* $[($ids : $tys)]*
          ($preId : $worldTy) : Option $worldTy :=
          let $postId : $worldTy := $post
          $term)
  defineChecked (Env.subjectName d.name) cmd

def invariantDecl (ref : Syntax) (name : String) (formula : Core.Expr)
    (usesHistory : Bool) (externals : List String) : CommandElabM Bool := withRef ref do
  let term ← run { declRef := ref } (expr formula)
  let insts ← instBinders externals
  let cmd ← if usesHistory then
      `(command| def $(declIdent ref name):ident $insts:bracketedBinder* ($preId : $worldTy)
          ($logId : $historyTy) : Bool := $term)
    else
      `(command| def $(declIdent ref name):ident $insts:bracketedBinder* ($preId : $worldTy) :
          Bool := $term)
  defineChecked (Env.subjectName name) cmd

def claimDecl (ref : Syntax) (title : String) (overState : Bool) (vars : Array Core.Binder)
    (premise conclusion : Core.Prop') (externals : List String) : CommandElabM Bool :=
    withRef ref do
  let statement ← run { declRef := ref } do
    let p ← prop premise
    let q ← prop conclusion
    let mut body ← `($p → $q)
    for b in vars.reverse do
      let ty ← (tyTerm none b.ty : CommandElabM Term)
      let id ← (varId b.name : CommandElabM Ident)
      body ← `(∀ ($id : $ty), $body)
    if overState then body ← `(∀ ($preId : $worldTy), $body)
    for name in externals.reverse do
      body ← `(∀ [$(mkCIdent (Env.externalClass name)):ident], $body)
    pure body
  let full : Name := .str `Claim title
  let name := mkIdentFrom ref[1] (`_root_ ++ full) (canonical := true)
  let cmd ← `(command| def $name:ident : Prop := $statement)
  defineChecked full cmd

def eventDecl (name : String) (fields : List (String × Ty)) : CommandElabM Bool := do
  let ids : Array Ident := fields.toArray.map fun (f, _) => localId f
  let types ← fields.toArray.mapM fun (_, t) => tyTerm none t
  let cmd ← `(command| structure $(publicIdent (Env.dataName name)):ident where
      $[($ids : $types)]*
    deriving DecidableEq, Inhabited)
  defineEventData name cmd

def historyDecl (events : List String) (externals : List String) : CommandElabM Bool := do
  let ids : Array Ident := events.toArray.map localId
  let types ← events.toArray.mapM fun n =>
    `($(mkCIdent ``Saniwa.Model.Set) $(mkCIdent (Env.subjectName n)))
  let full := Env.subjectName "History"
  let insts ← instBinders externals
  elabCommand (← `(command| structure $(publicIdent full):ident $insts:bracketedBinder* : Type where
    $[($ids : $types)]*))
  return (← getEnv).contains full

def onDecl (ref : Syntax) (event : String) (binder : Core.Binder)
    (body : Array Core.Stmt) (externals : List String) : CommandElabM Bool := withRef ref do
  let term ← run { declRef := ref, total := true } (stmts body.toList)
  let handler := (Env.subjectName event).str "apply"
  let param ← varId binder.name
  let post : Term := ⟨preId.raw⟩
  let insts ← instBinders externals
  let cmd ← `(command| def $(publicIdent handler):ident $insts:bracketedBinder*
      ($param : $(mkCIdent (Env.subjectName event))) ($preId : $worldTy) : $worldTy :=
      let $postId : $worldTy := $post
      $term)
  defineChecked handler cmd

end Saniwa.Emit
