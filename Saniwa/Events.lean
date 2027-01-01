import Saniwa.External.Binders
open Lean Elab Command

namespace Saniwa

def publicIdent (name : Name) : Ident := mkIdent (`_root_ ++ name)

def elabGenerated (name : Name) (cmd : Syntax) : CommandElabM Bool := do
  let earlier := (← get).messages
  modify fun s => { s with messages := {} }
  try
    withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand cmd)
    return (← getEnv).contains name && !(← get).messages.hasErrors
  finally
    modify fun s => { s with messages := earlier ++ s.messages }

private def unwritable (name : Name) : CommandElabM Ident :=
  return mkIdent (← MonadQuotation.addMacroScope name)

inductive Shape where
  | direct
  | option
  | except
  | outcome (okMade : Bool) (recorded : Option String)

structure RawRule where
  name : String
  ids : Array Ident
  types : Array Term
  publicTypes : Array Term
  args : Array Term
  shape : Shape
  okEvent : Option String
  errTy : Option Term
  optionalOk : Bool
  insts : TSyntaxArray ``Lean.Parser.Term.bracketedBinder := #[]

private def tuple (parts : Array Term) : CommandElabM Term := do
  if let #[only] := parts then return only
  `(⟨$parts,*⟩)

private def existsOver (ids : Array Ident) (types : Array Term) (body : Term) :
    CommandElabM Term := do
  let mut prop := body
  for (id, ty) in (ids.zip types).reverse do
    prop ← `(∃ $id:ident : $ty, $prop)
  return prop

def defineEventData (event : String) (cmd : Syntax) : CommandElabM Bool := do
  let space := .str `SubjectInstances event
  withScope (fun sc => { sc with currNamespace := space }) (elabCommand cmd)
  return (← getEnv).contains (Env.dataName event)

-- A private constructor alone does not stop `by constructor`, so the value carries its maker's proof.
def sealEventWith (tyTerm : Ty → CommandElabM Term) (raw : RawRule) (event : String)
    (fields : List (String × Ty)) (recorded : Bool) : CommandElabM Bool := do
  let rawFn := mkCIdent (.str (Env.subjectName raw.name) "raw")
  let dataField := mkIdent `data
  let madeField := mkIdent `made
  let call ← `($rawFn $(raw.ids)*)
  let done : Term ← if raw.optionalOk then `(some $dataField) else pure ⟨dataField.raw⟩
  let shape ← if recorded then do
      let some errTy := raw.errTy | throwError "internal error: missing failure type"
      let failure ← unwritable `failure
      `(∃ $failure:ident : $errTy,
        $call = $(mkCIdent ``Saniwa.Model.Outcome.recorded) $failure $dataField)
    else match raw.shape with
      | .direct => `($call = $dataField)
      | .option => `($call = some $dataField)
      | .except => `($call = Except.ok $done)
      | .outcome .. => `($call = $(mkCIdent ``Saniwa.Model.Outcome.ok) $done)
  let made ← existsOver raw.ids raw.types shape
  let full := Env.subjectName event
  let dataTy := mkCIdent (Env.dataName event)
  let insts := raw.insts
  let cmd ← `(command| structure $(publicIdent full):ident $insts:bracketedBinder* : Type where
      private mk ::
      $dataField:ident : $dataTy
      $madeField:ident : $made)
  unless ← elabGenerated full cmd do return false
  let ty := mkCIdent full
  elabCommand (← `(command| instance $insts:bracketedBinder* : DecidableEq $ty := fun a b =>
      decidable_of_iff (a.data = b.data)
        ⟨fun h => by cases a; cases b; cases h; rfl, fun h => by rw [h]⟩))
  for (field, fieldTy) in fields do
    let accessor := publicIdent (.str full field)
    let read := mkCIdent (.str (Env.dataName event) field)
    elabCommand (← `(command| def $accessor:ident $insts:bracketedBinder* (event : $ty) :
        $(← tyTerm fieldTy) :=
        $read event.data))
  return true

def wrapRule (raw : RawRule) (retTerm : Term) : CommandElabM Bool := do
  let rawFn := mkCIdent (.str (Env.subjectName raw.name) "raw")
  let call ← `($rawFn $(raw.args)*)
  let h ← unwritable `returned
  let d ← unwritable `data
  let e ← unwritable `failure
  let proof (extra : Array Term) : CommandElabM Term := do
    let made ← tuple (raw.args ++ extra)
    `(⟨$d, $made⟩)
  let okValue ← if raw.okEvent.isSome then proof #[⟨h.raw⟩] else pure ⟨d.raw⟩
  let done : Term ← if raw.optionalOk then `(some $d) else pure ⟨d.raw⟩
  let wrapped : Term ← if raw.optionalOk then `(some $okValue) else pure okValue
  let alt (pattern value : Term) : CommandElabM (TSyntax ``Lean.Parser.Term.matchAlt) :=
    `(Lean.Parser.Term.matchAltExpr| | $pattern:term => $value)
  let body ← match raw.shape with
    | .direct => do
      let made ← tuple (raw.args ++ #[← `(rfl)])
      `(⟨$call, $made⟩)
    | .option => `(match $h:ident : $call:term with
        | some $d => some $okValue
        | none => none)
    | .except => do
      let mut alts := #[← alt (← `(Except.ok $done)) (← `(Except.ok $wrapped)),
        ← alt (← `(Except.error $e)) (← `(Except.error $e))]
      if raw.optionalOk then alts := alts.push (← alt (← `(Except.ok none)) (← `(Except.ok none)))
      `(match $h:ident : $call:term with $alts:matchAlt*)
    | .outcome _ recorded => do
      let ok := mkCIdent ``Saniwa.Model.Outcome.ok
      let failed := mkCIdent ``Saniwa.Model.Outcome.failed
      let rec_ := mkCIdent ``Saniwa.Model.Outcome.recorded
      let recordedValue ← if recorded.isSome then proof #[⟨e.raw⟩, ⟨h.raw⟩] else pure ⟨d.raw⟩
      let mut alts := #[← alt (← `($ok $done)) (← `($ok $wrapped)),
        ← alt (← `($failed $e)) (← `($failed $e)),
        ← alt (← `($rec_ $e $d)) (← `($rec_ $e $recordedValue))]
      if raw.optionalOk then alts := alts.push (← alt (← `($ok none)) (← `($ok none)))
      `(match $h:ident : $call:term with $alts:matchAlt*)
  let full := Env.subjectName raw.name
  let ids := raw.ids
  let types := raw.publicTypes
  let insts := raw.insts
  let cmd ← `(command| def $(publicIdent full):ident $insts:bracketedBinder* $[($ids : $types)]* :
      $retTerm := $body)
  elabGenerated full cmd

def givesLemma (raw : RawRule) : CommandElabM Unit := do
  let full := Env.subjectName raw.name
  let some _ := raw.okEvent | return
  let fn := mkCIdent full
  let rawFn := mkCIdent (.str full "raw")
  let value ← unwritable `value
  let done : Term ← if raw.optionalOk then `(some $value) else pure ⟨value.raw⟩
  let returned ← match raw.shape with
    | .direct => return
    | .option => `(some $value)
    | .except => `(Except.ok $done)
    | .outcome .. => `($(mkCIdent ``Saniwa.Model.Outcome.ok) $done)
  let read := mkCIdent (.str (Env.subjectName raw.okEvent.get!) "data")
  let inner ← `($read $value)
  let doneData : Term ← if raw.optionalOk then `(some $inner) else pure inner
  let data ← match raw.shape with
    | .direct => return
    | .option => `(some $inner)
    | .except => `(Except.ok $doneData)
    | .outcome .. => `($(mkCIdent ``Saniwa.Model.Outcome.ok) $doneData)
  let ids := raw.ids
  let types := raw.publicTypes
  let args := raw.args
  let lemmaName := publicIdent (.str full "gives")
  let insts := raw.insts
  elabCommand (← `(command| @[grind →] theorem $lemmaName:ident
      $insts:bracketedBinder* $[($ids : $types)]* ($value:ident : _) :
      $fn $ids* = $returned → $rawFn $args* = $data := by
        unfold $fn:ident
        split <;> intro h <;> cases h <;> assumption))

end Saniwa
