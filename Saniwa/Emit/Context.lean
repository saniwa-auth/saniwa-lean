import Saniwa.Env
open Lean Elab Command

namespace Saniwa.Emit

def preId : Ident := mkIdent (Name.mkSimple "pre state")
def postId : Ident := mkIdent (Name.mkSimple "post state")
def hookId : Ident := mkIdent (Name.mkSimple "added updates")
def logId : Ident := mkIdent (Name.mkSimple "event history")

def worldTy : Term := mkCIdent (Env.modelName "World")
def historyTy : Term := mkCIdent (Env.subjectName "History")

def localId (name : String) : Ident := mkIdent (Name.mkSimple name)

def varName (name : String) : CommandElabM Name := do
  let plain := Name.mkSimple name
  let env ← getEnv
  let found ← liftCoreM (resolveGlobalName plain)
  let constant := found.any fun (c, rest) => rest.isEmpty &&
    ((env.find? c matches some (.ctorInfo _)) || hasMatchPatternAttribute env c)
  return if constant then Name.mkSimple s!"{name} local" else plain

def varId (name : String) : CommandElabM Ident := return mkIdent (← varName name)

def sourceId (b : Core.Binder) : CommandElabM Ident :=
  return mkIdentFrom b.ref (← varName b.name)

partial def tyTerm (rawFor : Option String) : Ty → CommandElabM Term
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

def hookTyTerm (ty : Ty) : CommandElabM Term := do
  `($(← tyTerm none ty) → $worldTy → $worldTy → Option $worldTy)

structure Ctx where
  declRef : Syntax
  rawFor : Option String := none
  dependent : Bool := false
  history : Bool := false
  total : Bool := false

structure Facts where
  facts : List String := []
  fresh : Nat := 0

abbrev M := ReaderT Ctx (StateT Facts CommandElabM)

def run {α : Type} (ctx : Ctx) (x : M α) (facts : List String := []) : CommandElabM α :=
  return (← (x.run ctx).run { facts }).1

def withFact {α : Type} (fact : String) (x : M α) : M α := do
  let old := (← get).facts
  modify fun s => { s with facts := old ++ [fact] }
  let a ← x
  modify fun s => { s with facts := old }
  return a

def factName : M Ident :=
  modifyGet fun s => (mkIdent (Name.mkSimple s!"fact {s.fresh}"), { s with fresh := s.fresh + 1 })

def branch (cond yes no : Term) : M Term := do
  let h ← factName
  if (← read).dependent then `(if $h:ident : $cond then $yes else $no)
  else `(if $cond then $yes else $no)

def matchOn (h : Ident) (scrutinee : Term)
    (alts : Array (TSyntax ``Lean.Parser.Term.matchAlt)) : M Term := do
  if (← read).dependent then `(match $h:ident : $scrutinee:term with $alts:matchAlt*)
  else `(match $scrutinee:term with $alts:matchAlt*)

def stateRead (name : String) : M Term := do
  withRef (← read).declRef
    `($(mkCIdent ((Env.modelName "World").str name)) $preId)

end Saniwa.Emit
