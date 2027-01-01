import Saniwa.Load
import Tests.Semantics.Encode

namespace Tests.Semantics

open Lean Elab Term Command
open Saniwa.Model

elab "ir_literal%" : term => do
  let text ← liftCommandElabM <| IO.FS.withTempFile fun _ path => do
    elabCommand (← `(command| #saniwa_ir $(Syntax.mkStrLit path.toString)))
    IO.FS.readFile path
  return mkStrLit text

structure Case where
  label : String
  agrees : Bool
  enabled : Bool

abbrev Runner := Value → List Value → Except String (Option Value)

class Comparable (F : Type) where
  cases : F → Runner → List Value → List Case

private def judge {β : Type} (label : String) (expected : Option β) (same : β → Value → Bool)
    (actual : Except String (Option Value)) : Case :=
  let enabled := expected.isSome
  match actual with
  | .error e => { label := s!"{label}: {e}", agrees := false, enabled }
  | .ok found =>
    let agrees := match expected, found with
      | none, none => true
      | some x, some v => same x v
      | _, _ => false
    let shown := (found.map (·.key)).getD "does not happen"
    { label := s!"{label}: Lean {if enabled then "happens" else "does not happen"}, IR {shown}",
      agrees, enabled }

private def argsText (args : List Value) : String := " ".intercalate (args.map (·.key))

instance (priority := low) {β : Type} [ToValue β] : Comparable β where
  cases x run args :=
    [judge (argsText args) (some x) (fun x v => toValue x == v)
      (run (Fixture.value {}) args)]

instance : Comparable (World → Option World) where
  cases f run args :=
    fixtures.zipIdx.map fun (s, i) =>
      judge s!"state {i} args {argsText args}" (f s.world) sameWorld (run s.value args)

instance : Comparable (World → Bool) where
  cases f run args :=
    fixtures.zipIdx.map fun (s, i) =>
      let expected := f s.world
      let c := judge s!"state {i}" (some expected) (fun x v => toValue x == v) (run s.value args)
      { c with enabled := expected }

instance {α β : Type} [Domain α] [Comparable β] : Comparable (α → β) where
  cases f run args :=
    (Domain.values (α := α)).flatMap fun (x, v) => Comparable.cases (f x) run (args ++ [v])

variable {F : Type} [Comparable F]

def cases (program : Program) (name : String) (f : F) : List Case :=
  Comparable.cases f (program.run externs name) []

def agrees (program : Program) (name : String) (f : F) : Bool :=
  let found := cases program name f
  !found.isEmpty && found.all (·.agrees)

def exercised (program : Program) (name : String) (f : F) : Bool :=
  let found := cases program name f
  found.any (·.enabled) && found.any (!·.enabled)

def expectAgreement (program : Program) (name : String) (f : F) : IO Unit := do
  let found := cases program name f
  if found.isEmpty then throw (IO.userError s!"{name}: nothing was compared")
  let wrong := found.filter (!·.agrees)
  unless wrong.isEmpty do
    throw <| IO.userError <|
      s!"{name}: {wrong.length} of {found.length} combinations differ\n" ++
        "\n".intercalate ((wrong.take 3).map (·.label))

end Tests.Semantics
