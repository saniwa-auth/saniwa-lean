import Saniwa.Wait
import Saniwa.External.Grammar
import Std.Data.TreeSet
open Lean

/-!
The declarations that are waiting, and which of them to translate again.
The translation itself finds what a declaration waits for.
-/

namespace Saniwa.Deps

/-- What a declaration provides to the others, read from its header. -/
inductive Shape where
  | rule (name : String)
  | transition (name : String)
  | invariant (name : String)
  | action (name : String)
  | event (name maker : String)
  | history
  | handler (event : String)
  | group (name : String)
  | type (name : String)
  | value (name : String)
  | state (vars : List String)
  | external (name : String)
  | other
  deriving Inhabited

def shapeOf (d : Syntax) : Shape :=
  let k := d.getKind
  if k == ``saniwaRule then .rule (Env.declName d)
  else if k == ``saniwaTransition then .transition (Env.declName d)
  else if k == ``saniwaInvariant then .invariant (Env.declName d)
  else if k == ``saniwaAction || k == ``saniwaAttack then .action (Env.declName d)
  else if k == ``saniwaEvent then .event (Env.declName d) (Env.nameOf d[6])
  else if k == ``saniwaHistory then .history
  else if k == ``saniwaOn then .handler (Env.nameOf d[1])
  else if k == ``saniwaGroup then .group (Env.nameOf d[1])
  else if typeDeclKinds.contains k then .type (Env.declName d)
  else if valueDeclKinds.contains k then .value (Env.declName d)
  else if k == ``saniwaState then .state (d[1].getArgs.toList.map fun line => Env.nameOf line[0])
  else if k == ``saniwaExternal then .external (Env.declName d)
  else .other

def Shape.name? : Shape → Option String
  | .rule n | .transition n | .invariant n | .action n | .event n _ => some n
  | .type n | .value n | .external n => some n
  | .history | .handler _ | .group _ | .state _ | .other => none

def Shape.provides : Shape → List Key
  | .rule n | .external n => [.fn n, .callable n]
  | .transition n => [.fn n]
  | .event n _ => [.eventData n]
  | .history => [.history]
  | .handler e => [.handler e]
  | .group g => [.group g]
  | .type n => [.type n]
  | .value n => [.value n, .constant n]
  | .state vars => .state :: vars.map .value
  | .invariant _ | .action _ | .other => []

def Shape.label? : Shape → Option String
  | .handler e => some (Key.handler e).label
  | .state _ => some stateBlockLabel
  | s => s.name?

def failedHandlers (failed : List String) : List String :=
  let head := (Key.handler "").label
  (failed.filter (·.startsWith head)).map fun label => (label.drop head.length).toString

inductive Stage where
  | announced
  | pending
  | settled
  deriving Inhabited, BEq

structure Entry where
  decl : Syntax
  shape : Shape
  stage : Stage
  blocked : Option Awaited := none
  deriving Inhabited

/-- A pending entry is either ready or listed under the key that it waits for. -/
structure Queue where
  entries : Array Entry := #[]
  ready : Std.TreeSet Nat := {}
  waiters : Std.HashMap Key (Array Nat) := {}
  providers : Std.HashMap Key Nat := {}
  events : Array (Nat × String × String) := #[]
  deriving Inhabited

namespace Queue

def size (q : Queue) : Nat := q.entries.size

def announce (q : Queue) (decls : Array Syntax) : Queue :=
  decls.foldl (init := q) fun q d =>
    let shape := shapeOf d
    { q with
      entries := q.entries.push { decl := d, shape, stage := .announced }
      providers := shape.provides.foldl (init := q.providers) fun p k => p.insert k (p.getD k 0 + 1)
      events := match shape with
        | .event name maker => q.events.push (q.entries.size, name, maker)
        | _ => q.events }

def enqueue (q : Queue) (id : Nat) : Queue :=
  { q with
    entries := q.entries.modify id fun e => { e with stage := .pending }
    ready := q.ready.insert id }

def wake (q : Queue) (key : Key) : Queue :=
  (q.waiters.getD key #[]).foldl (init := { q with waiters := q.waiters.erase key }) fun q id =>
    let listed := q.entries[id]?.any fun e => e.blocked.any (·.key == key)
    if !listed then q else
    { q with
      entries := q.entries.modify id fun e => { e with blocked := none }
      ready := q.ready.insert id }

def wakeAll (q : Queue) : Queue := q.waiters.keys.foldl wake q

def park (q : Queue) (id : Nat) (needed : Awaited) : Queue :=
  { q with
    entries := q.entries.modify id fun e => { e with blocked := some needed }
    ready := q.ready.erase id
    waiters := q.waiters.insert needed.key ((q.waiters.getD needed.key #[]).push id) }

def settle (q : Queue) (id : Nat) : Queue :=
  let provided := (q.entries[id]?.map (·.shape.provides)).getD []
  let q := { q with
    entries := q.entries.modify id fun e => { e with stage := .settled, blocked := none }
    ready := q.ready.erase id
    providers := provided.foldl (init := q.providers) fun p k => p.insert k (p.getD k 0 - 1)
    events := q.events.filter (·.1 != id) }
  provided.foldl wake q

def outlook (q : Queue) (id : Nat) (forced : Bool) : Outlook :=
  { coming := fun k => q.providers.getD k 0 > 0
    own := (q.entries[id]?.map (·.shape.provides)).getD []
    events := q.events.map (·.2)
    forced }

def pending (q : Queue) : List Nat :=
  (List.range q.size).filter fun id => q.entries[id]?.any (·.stage == .pending)

def waiting (q : Queue) : List Entry :=
  q.entries.toList.filter (·.stage == .pending)

def isPendingName (q : Queue) (name : String) : Bool :=
  q.entries.any fun e => e.stage == .pending && e.shape.name? == some name

def makers (q : Queue) : List (String × Syntax × String) :=
  q.entries.toList.filterMap fun e => match e.shape with
    | .event name maker => some (name, e.decl[6], maker)
    | _ => none

end Queue

inductive Stuck where
  | undefined (ref : Syntax) (name : String)
  | noMaker (ref : Syntax) (event maker : String)
  | broken (ref : Syntax) (name : String)
  | recursive (ref : Syntax)
  deriving Inhabited

def Stuck.ref : Stuck → Syntax
  | .undefined r _ | .noMaker r .. | .broken r _ | .recursive r => r

def Stuck.message : Stuck → String
  | .undefined _ name => s!"undefined rule or function: {name}"
  | .noMaker _ event maker =>
    s!"the rule {maker}, which creates {event}, is missing or has an error"
  | .broken _ name =>
    s!"this declaration is not checked, because the definition of {name} has an error"
  | .recursive _ => "this declaration is recursive. Recursive definitions are not allowed"

private def target : Key → Key
  | .sealed e | .eventData e => .fn e
  | .type n | .value n | .constant n | .callable n => .fn n
  | k => k

private def rank : Key → Nat
  | .fn _ | .callable _ => 0
  | .sealed _ => 1
  | .eventData _ | .history | .handler _ | .group _ => 2
  | .type _ => 3
  | .value _ | .constant _ => 4
  | .state => 5

private def position (ref : Syntax) : Nat := (ref.getPos?.map (·.byteIdx)).getD 0

private def ordered (needs : List Awaited) : List Awaited :=
  let sorted := needs.mergeSort fun a b =>
    rank a.key < rank b.key || (rank a.key == rank b.key && position a.ref ≤ position b.ref)
  sorted.foldl (init := []) (fun kept n =>
    if kept.any (fun k => k.key == n.key && position k.ref == position n.ref) then kept
    else kept ++ [n])

private def ownKeys (shape : Shape) : List Key :=
  match shape.name? with
  | some n => [.fn n]
  | none => shape.provides.map target

private def spread (rows : List (Entry × List Awaited)) : Nat → List Key → List Key
  | 0, broken => broken
  | fuel + 1, broken =>
    spread rows fuel <| rows.foldl (init := broken) fun broken (e, missing) =>
      if missing.any (fun n => broken.contains (target n.key)) then broken ++ ownKeys e.shape
      else broken

private def reachable (next : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, found => found
  | fuel + 1, found =>
    let new := ((found.flatMap next).filter (!found.contains ·)).eraseDups
    if new.isEmpty then found else reachable next fuel (found ++ new)

def leftovers (waitingFor : List (Entry × List Awaited)) (makerOf : String → Option String)
    (comingMaker : String → Option String) (failed : List String) : List Stuck :=
  let waiting := waitingFor.filterMap (·.1.shape.name?)
  let rows := waitingFor.map fun (e, needs) => (e, ordered (needs.filter (!·.key.weak)))
  let unknown (n : Awaited) : Bool :=
    n.key.untilDefined && !waiting.contains n.key.label && !failed.contains n.key.label
  let origins := rows.flatMap fun (e, missing) =>
    if missing.any unknown then ownKeys e.shape else []
  let broken := spread rows rows.length (failed.map .fn ++ origins)
  let maker (n : String) := makerOf n <|> comingMaker n
  let provides (t : Entry) (n : Awaited) : Bool :=
    (ownKeys t.shape).contains (target n.key) || match n.key with
      | .sealed e => t.shape.name?.isSome && maker e == t.shape.name?
      | _ => false
  let dependencies (i : Nat) : List Nat :=
    match rows[i]? with
    | some (_, missing) => (List.range rows.length).filter fun j =>
        (rows[j]?).any fun (t, _) => missing.any (provides t)
    | none => []
  let label (n : Awaited) : String :=
    if rows.any (fun (t, _) => (t.shape matches .state _) && provides t n) then stateBlockLabel
    else n.key.label
  rows.zipIdx.flatMap fun ((e, missing), i) =>
    match missing.filter unknown with
    | [] =>
      let recursive := [Stuck.recursive (Env.nameIdent e.decl)]
      match missing.find? fun n => broken.contains (target n.key) with
      | some n => [.broken n.ref (label n)]
      | none =>
        if (reachable dependencies rows.length (dependencies i)).contains i then recursive
        else match missing.find? fun n => rows.any fun (t, _) => provides t n with
          | some n => [.broken n.ref (label n)]
          | none => recursive
    | found => found.map fun n => match makerOf n.key.label with
      | some m => .noMaker n.ref n.key.label m
      | none => .undefined n.ref n.key.label

end Saniwa.Deps
