import Saniwa.Emit.Forms
open Lean Elab Command

namespace Saniwa.Emit

def renameIn (text : String) (names : List (String × String)) : String :=
  let inName (c : Char) := c.isAlphanum || c == '_' || c == '.'
  let replace (word : String) :=
    match names.find? fun (p, _) => word == p || word.startsWith (p ++ ".") with
    | some (p, a) => a ++ (word.drop p.length).toString
    | none => word
  let (out, word) := text.toList.foldl (init := ("", "")) fun (out, word) c =>
    if inName c then (out, word.push c) else (out ++ replace word ++ c.toString, "")
  out ++ replace word

def obligation (head : Syntax) (name param condition : String) (params : List String)
    (args : Array Core.Expr) : M Term := do
  let facts := (← get).facts
  let passed := params.zip (args.toList.map (Env.srcText ·.info.outer))
  let needed := renameIn condition passed
  let known := if facts.isEmpty then "  (none)"
    else "\n".intercalate (facts.map (s!"  - {·}"))
  let here := if needed == condition then "" else s!"This call must establish {needed}.\n"
  let message := s!"{name} requires {condition} for parameter {param}, but this is not established at this position.\n{here}Conditions known at this position:\n{known}\nTo fix: write \"require {needed} else <failure value>\" before the call, or call {name} inside a match or if branch where {needed} holds."
  withRef head `(saniwa_obligation% $(Syntax.mkStrLit message))

partial def expr (e : Core.Expr) : M Term := withRef e.ref do
  let env ← getEnv
  match e with
  | .var _ b => return ⟨(← varId b.name).raw⟩
  | .state _ name => stateRead name
  | .happened _ event =>
    let field := mkCIdent ((Env.subjectName "History").str event)
    withRef (← read).declRef `($field $logId)
  | .extern i fn args =>
    if i.ref.isIdent && args.isEmpty then return mkCIdentFrom i.ref (Env.modelName fn)
    let target := if (Env.externalOf env fn).isSome then (Env.externalClass fn).str "run"
      else Env.modelName fn
    let head := mkCIdentFrom i.head target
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
    let bound ← sourceId b
    `($(mkCIdent ``Saniwa.Model.Set.all) $s (fun $bound => $inner))
  | .isSome _ scrutinee b body =>
    let a ← expr scrutinee
    let h ← factName
    let inner ← withFact s!"{Env.srcText scrutinee.info.outer} = Some({b.name})" <| expr body
    let bound ← sourceId b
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
  | .text i value =>
    let .named n := i.ty | throwError "internal error: a string without a named type"
    `($(mkCIdent ((Env.modelName n).str "mk")) $(Syntax.mkStrLit value))
  | .const i name => return mkCIdentFrom i.ref (Env.modelName name)
  | .raw i name target =>
    match target with
    | .none => return ⟨i.ref⟩
    | .some t => `($(← expr t).$(localId name):ident)
  | .int _ value => intLit value
  | .le _ a b => `(decide ($(← expr a) ≤ $(← expr b)))
  | .gt _ a b => `(decide ($(← expr a) > $(← expr b)))
  | .ge _ a b => `(decide ($(← expr a) ≥ $(← expr b)))
  | .or _ a b => `(($(← expr a) || $(← expr b)))
  | .forSome _ b set body =>
    let s ← expr set
    let inner ← expr body
    let bound ← sourceId b
    `($(mkCIdent ``Saniwa.Model.Set.any) $s (fun $bound => $inner))
  | .durationLit _ value =>
    `($(mkCIdent ``Saniwa.Model.Duration.mk) $(Syntax.mkNumLit (toString value)))
  | .seconds _ value =>
    `(($(mkCIdent ``Saniwa.Model.Duration.seconds) $(← expr value) : $(mkCIdent ``Int)))
  | .setLit i items => setLit i.ty (← items.mapM expr)
  | .mapLit i entries => mapLit i.ty (← entries.mapM fun (k, v) => return (← expr k, ← expr v))
  | .marked _ _ body => expr body
  | .isCase _ scrutinee ctor cases b body =>
    let a ← expr scrutinee
    let .named type := scrutinee.ty | throwError "internal error: case test of a value without cases"
    let h ← factName
    let inner ← withFact s!"{Env.srcText scrutinee.info.outer} = {ctor}({b.name})" <| expr body
    let bound ← sourceId b
    let head := mkCIdent (Env.modelName type ++ Name.mkSimple ctor)
    let mut alts := #[← `(Lean.Parser.Term.matchAltExpr| | $head:ident $bound => $inner)]
    if cases.length > 1 then
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
    let found ← matchOn h a alts
    `(($found))

partial def prop : Core.Prop' → M Term
  | .not ref a => withRef ref do `((¬ $(← prop a)))
  | .and ref a b => withRef ref do `(($(← prop a) ∧ $(← prop b)))
  | .eq ref a b => withRef ref do `($(← expr a) = $(← expr b))
  | .lt ref a b => withRef ref do `($(← expr a) < $(← expr b))
  | .isError ref a => withRef ref do
    let t ← expr a
    if a.ty matches .outcome .. then
      `(((∃ e, $t = $(mkCIdent ``Saniwa.Model.Outcome.failed) e) ∨
        (∃ e r, $t = $(mkCIdent ``Saniwa.Model.Outcome.recorded) e r)))
    else `((∃ e, $t = Except.error e))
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
  | .or ref a b => withRef ref do `(($(← prop a) ∨ $(← prop b)))
  | .le ref a b => withRef ref do `($(← expr a) ≤ $(← expr b))
  | .gt ref a b => withRef ref do `($(← expr a) > $(← expr b))
  | .ge ref a b => withRef ref do `($(← expr a) ≥ $(← expr b))

end Saniwa.Emit
