import Saniwa.Emit.Expr
import Saniwa.Events
open Lean Elab Command

namespace Saniwa.Emit

private def emptySet : CommandElabM Term := `($(mkCIdent ``Saniwa.Model.Set.ofList) [])

private def emptyMap : CommandElabM Term := `($(mkCIdent ``Saniwa.Model.Map.ofList) [])

def missingTerm : Ty → CommandElabM Term
  | .bool => return mkCIdent ``Bool.false
  | .int => `((0 : $(mkCIdent ``Int)))
  | .named "Duration" => `($(mkCIdent ``Saniwa.Model.Duration.mk) 0)
  | .named _ => return mkCIdent ``Inhabited.default
  | .option _ => return mkCIdent ``Option.none
  | .set _ => emptySet
  | .map .. => emptyMap
  | .result .. | .outcome .. => throwError "internal error: this type has no missing value"

private def modelIdent (ref : Syntax) (name : String) : Ident :=
  mkIdentFrom (Env.nameIdent ref) (`_root_ ++ Env.modelName name) (canonical := true)

private def withMissing (name : String) (value : Term) : CommandElabM Bool := do
  let ty := mkCIdent (Env.modelName name)
  let space := .str `SaniwaInstances name
  let earlier := (← get).messages
  modify fun s => { s with messages := {} }
  try
    withScope (fun sc => { sc with currNamespace := space }) do
      elabCommand (← `(command| instance : $(mkCIdent ``Inhabited) $ty := ⟨$value⟩))
    return !(← get).messages.hasErrors
  finally
    modify fun s => { s with messages := earlier ++ s.messages }

private def structureOf (ref : Syntax) (name : String) (fields : List (Name × Term)) :
    CommandElabM Bool := do
  let ids : Array Ident := fields.toArray.map fun (f, _) => mkIdent f
  let types : Array Term := fields.toArray.map (·.2)
  let cmd ← `(command| structure $(modelIdent ref name):ident where $[($ids : $types)]*
    deriving $(mkCIdent ``DecidableEq):ident)
  elabGenerated (Env.modelName name) cmd

private def inductiveOf (ref : Syntax) (name : String) (cases : List (String × Option Ty)) :
    CommandElabM Bool := do
  let constructors ← cases.toArray.mapM fun (c, payload) => do
    match payload with
    | some ty =>
      `(Lean.Parser.Command.ctor| | $(localId c):ident ($(localId "value") : $(← tyTerm none ty)))
    | none => `(Lean.Parser.Command.ctor| | $(localId c):ident)
  let cmd ← `(command| inductive $(modelIdent ref name):ident : Type where
      $constructors:ctor*
    deriving $(mkCIdent ``DecidableEq):ident)
  elabGenerated (Env.modelName name) cmd

private def stringType (ref : Syntax) (name : String) : CommandElabM Bool := do
  unless ← structureOf ref name [(`value, mkCIdent ``String)] do return false
  withMissing name (← `($(mkCIdent ((Env.modelName name).str "mk")) ""))

private def wellFormedOf (ref : Syntax) (name : String) (charset : Option Text.Charset)
    (length : Option (Nat × Nat)) (uri : Bool) : CommandElabM Bool := do
  let full := (Env.modelName name).str "wellFormed"
  let param := localId "checked"
  let value ← `($(mkCIdent ((Env.modelName name).str "value")) $param)
  let charsetTerm ← match charset with
    | some c => `($(mkCIdent ``Option.some)
        $(mkCIdent ((``Saniwa.Text.Charset).str c.name)))
    | none => pure (mkCIdent ``Option.none : Term)
  let lengthTerm ← match length with
    | some (min, max) => `($(mkCIdent ``Option.some) ($(quote min), $(quote max)))
    | none => pure (mkCIdent ``Option.none : Term)
  let plain ← `($(mkCIdent ``Saniwa.Text.wellFormed) $charsetTerm $lengthTerm $value)
  let body ← if uri then
      `($plain && !(($value).isEmpty) && $(mkCIdent ``Saniwa.Text.isUri) $value)
    else pure plain
  let id := mkIdentFrom (Env.nameIdent ref) (`_root_ ++ full) (canonical := true)
  let cmd ← `(command| def $id:ident ($param : $(mkCIdent (Env.modelName name))) :
      $(mkCIdent ``Bool) := $body)
  elabGenerated full cmd

def typeDecl (d : Core.TypeDecl) : CommandElabM Bool := withRef d.ref do
  match d.shape with
  | .identifier => stringType d.ref d.name
  | .text charset length uri =>
    unless ← stringType d.ref d.name do return false
    wellFormedOf d.ref d.name charset length uri
  | .enum cases =>
    unless ← inductiveOf d.ref d.name (cases.map (·, none)) do return false
    let some first := cases.head? | return false
    withMissing d.name (mkCIdent ((Env.modelName d.name).str first))
  | .union cases =>
    unless ← inductiveOf d.ref d.name cases do return false
    let some (first, payload) := cases.head? | return false
    let head := mkCIdent ((Env.modelName d.name).str first)
    let value ← match payload with
      | some ty => `($head $(← missingTerm ty))
      | none => pure (head : Term)
    withMissing d.name value
  | .record fields =>
    let typed ← fields.mapM fun (f, ty) => return (Name.mkSimple f, ← tyTerm none ty)
    unless ← structureOf d.ref d.name typed do return false
    let ids : Array Ident := fields.toArray.map fun (f, _) => localId f
    let values ← fields.toArray.mapM fun (_, ty) => missingTerm ty
    withMissing d.name (← `({ $[$ids:ident := $values],* }))
  | .duration => return true

private def define (full : Name) (cmd : Syntax) : CommandElabM Bool := do
  unless ← elabGenerated full cmd do return false
  return !((← getEnv).find? full |>.bind (·.value?) |>.any (·.hasSorry))

def valueDecl (d : Core.ValueDecl) : CommandElabM Bool := withRef d.ref do
  let term ← run { declRef := d.ref } (expr d.value)
  let ty ← tyTerm none d.ty
  let cmd ← `(command| def $(modelIdent d.ref d.name):ident : $ty := $term)
  unless ← define (Env.modelName d.name) cmd do return false
  modifyEnv fun env => declaredValueExt.tag env (Env.modelName d.name)
  return true

def stateDecl (ref : Syntax) (vars : Array Core.StateVar) : CommandElabM Bool := withRef ref do
  let world := Env.modelName "World"
  let ids : Array Ident := vars.map fun v => localId v.name
  let types ← vars.mapM fun v => tyTerm none v.ty
  let worldIdent := mkIdentFrom ref (`_root_ ++ world) (canonical := true)
  unless ← elabGenerated world
      (← `(command| structure $worldIdent:ident where $[($ids : $types)]*)) do
    return false
  let values ← vars.mapM fun v => do
    match v.initial with
    | some e => run { declRef := ref } (expr e)
    | none => match v.ty with
      | .set _ => emptySet
      | _ => emptyMap
  let initial := world.str "initial"
  let cmd ← `(command| def $(publicIdent initial):ident : $(mkCIdent world) :=
      { $[$ids:ident := $values],* })
  define initial cmd

end Saniwa.Emit
