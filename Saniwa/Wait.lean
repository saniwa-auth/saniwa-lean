import Saniwa.Env
open Lean

namespace Saniwa

inductive Key where
  | fn (name : String)
  | callable (name : String)
  | sealed (event : String)
  | type (name : String)
  | value (name : String)
  | constant (name : String)
  | state
  | eventData (event : String)
  | history
  | handler (event : String)
  | group (name : String)
  deriving Inhabited, BEq, Hashable

def Key.label : Key → String
  | .fn n | .callable n | .sealed n | .eventData n | .group n | .type n | .value n
  | .constant n => n
  | .state => stateBlockLabel
  | .history => "history"
  | .handler e => s!"on {e}"

def Key.weak : Key → Bool
  | .handler _ => true
  | _ => false

def Key.untilDefined : Key → Bool
  | .fn _ | .sealed _ => true
  | _ => false

private def isStateField (env : Environment) (n : String) : Bool :=
  isStructure env (Env.modelName "World") &&
    (getStructureFields env (Env.modelName "World")).contains (Name.mkSimple n)

def Key.isDefined (env : Environment) : Key → Bool
  | .fn n => Env.builtins.contains n || (Env.externOf env n).isSome ||
      (Env.ruleOf env n).isSome || (Env.transitionOf env n).isSome ||
      (Env.externalOf env n).isSome
  | .callable n => (Env.ruleOf env n).isSome || (Env.externalOf env n).isSome
  | .sealed e => env.contains (Env.subjectName e)
  | .type n => ["Int", "Bool"].contains n || env.contains (Env.modelName n) ||
      (Env.eventOf env n).isSome
  | .value n => Env.builtins.contains n || ["true", "false", "None"].contains n ||
      env.contains (Env.modelName n) || isStateField env n ||
      (Env.groupOf env n).isSome || (Env.eventOf env n).isSome
  | .constant n => (Env.valueOf env n).isSome
  | .state => env.contains (Env.modelName "World")
  | .eventData e => (Env.eventOf env e).isSome
  | .history => !(Env.historyEvents env).isEmpty
  | .handler e => Env.handles env e
  | .group g => (Env.groupOf env g).isSome

structure Awaited where
  key : Key
  ref : Syntax
  ctor : Option (String × Key) := none
  onlyWhileComing : Bool := false
  deriving Inhabited

def Awaited.untilEnd (a : Awaited) : Bool :=
  !a.onlyWhileComing && (a.key matches .type _ | .value _ | .state)

structure Outlook where
  coming : Key → Bool := fun _ => false
  own : List Key := []
  events : Array (String × String) := #[]
  forced : Bool := false
  survey : Bool := false

def Outlook.waits (o : Outlook) (env : Environment) (a : Awaited) : Bool :=
  if a.key.isDefined env then false else
  match a.ctor.filter (Env.isCtorName env ·.1) with
  | some (_, provider) => !o.own.contains a.key && o.coming provider
  | none =>
    a.key.untilDefined ||
      if a.key.weak then !o.forced && o.coming a.key
      else o.coming a.key || (a.untilEnd && !o.forced)

end Saniwa
