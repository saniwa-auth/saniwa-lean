import Saniwa.Env
import Saniwa.Vocabulary.Refs
import Saniwa.External.Grammar
open Lean Elab Command

namespace Saniwa.Deps

inductive Key where
  | fn (name : String)
  | eventData (event : String)
  | sealed (event : String)
  | history
  | handler (event : String)
  | group (name : String)
  | type (name : String)
  | value (name : String)
  | state
  deriving Inhabited, BEq

inductive Wait where
  | untilDefined
  | whileProvided
  | weak
  deriving Inhabited, BEq

def Key.wait : Key → Wait
  | .fn _ | .sealed _ => .untilDefined
  | .eventData _ | .history | .group _ | .type _ | .value _ | .state => .whileProvided
  | .handler _ => .weak

def Key.label : Key → String
  | .fn n | .sealed n | .eventData n | .group n | .type n | .value n => n
  | .state => stateBlockLabel
  | .history => "history"
  | .handler e => s!"on {e}"

structure Need where
  key : Key
  ref : Syntax
  mayBeCtor : Bool := false
  untilEnd : Bool := false
  deriving Inhabited

inductive Shape where
  | rule (name : String)
  | transition (name : String) (apply? : Option Syntax)
  | invariant (name : String) (happened? : Option Syntax)
  | action (name : String)
  | event (name maker : String)
  | history
  | handler (event : String) (unchanged : Array Syntax)
  | group (name : String)
  | type (name : String)
  | value (name : String)
  | state (vars : List String)
  | external (name : String)
  | other
  deriving Inhabited

def Shape.name? : Shape → Option String
  | .rule n | .transition n _ | .invariant n _ | .action n | .event n _ => some n
  | .type n | .value n | .external n => some n
  | .history | .handler .. | .group _ | .state _ | .other => none

def Shape.provides : Shape → List Key
  | .rule n | .transition n _ | .external n => [.fn n]
  | .event n _ => [.eventData n]
  | .history => [.history]
  | .handler e _ => [.handler e]
  | .group g => [.group g]
  | .type n => [.type n]
  | .value n => [.value n]
  | .state vars => .state :: vars.map .value
  | .invariant .. | .action _ | .other => []

structure Summary where
  decl : Syntax
  shape : Shape
  calls : Array Need
  events : Array Syntax
  types : Array Syntax := #[]
  values : Array Refs.Ref := #[]
  deriving Inhabited

private partial def nodes (p : Syntax → Bool) (stx : Syntax) : Array Syntax :=
  stx.getArgs.foldl (fun found a => found ++ nodes p a) (if p stx then #[stx] else #[])

private def callHeads (d : Syntax) : Array (Syntax × Bool) :=
  (nodes (fun s => s.getKind == ``stmtRun ||
      (s.getNumArgs == 4 && s[0].isIdent && Env.atomText s[1] == "(")) d).map
    fun s => if s.getKind == ``stmtRun then (s[1], false) else (s[0], true)

private def eventRefs (d : Syntax) : Array Syntax :=
  if d.getKind == ``saniwaExternal then #[] else
  let idents (s : Syntax) := nodes (·.isIdent) s
  let inside := (nodes (fun _ => true) d).flatMap fun s =>
    let k := s.getKind
    if k == ``tyNamed then idents s
    else if s.getNumArgs == 4 && s[0].isIdent && Env.atomText s[1] == "{" then #[s[0]]
    else if s.getNumArgs == 4 && s[0].isIdent && Env.atomText s[1] == "(" &&
        Env.nameOf s[0] == "happened" then idents s[2]
    else #[]
  let k := d.getKind
  if k == ``saniwaRule then inside ++ ((d[5].getArgs[2]?).map idents).getD #[]
  else if k == ``saniwaHistory then inside ++ idents d[1]
  else if k == ``saniwaOn then inside.push d[1]
  else inside

private def typeRefs (d : Syntax) : Array Syntax :=
  let idents (s : Syntax) := nodes (·.isIdent) s
  let inside := (nodes (fun _ => true) d).flatMap fun s =>
    if s.getKind == ``tyNamed then idents s
    else if s.getNumArgs == 4 && s[0].isIdent && Env.atomText s[1] == "{" then #[s[0]]
    else #[]
  if d.getKind == ``saniwaRule || d.getKind == ``saniwaExternal then
    inside ++ ((d[5].getArgs[1]?).map idents).getD #[]
  else inside

private def shapeOf (d : Syntax) (calls : Array Syntax) : Shape :=
  let k := d.getKind
  if k == ``saniwaRule then .rule (Env.declName d)
  else if k == ``saniwaTransition then
    .transition (Env.declName d) ((nodes (·.getKind == ``stmtApply) d)[0]?)
  else if k == ``saniwaInvariant then
    .invariant (Env.declName d) (calls.find? (Env.nameOf · == "happened"))
  else if k == ``saniwaAction || k == ``saniwaAttack then .action (Env.declName d)
  else if k == ``saniwaEvent then .event (Env.declName d) (Env.nameOf d[6])
  else if k == ``saniwaHistory then .history
  else if k == ``saniwaOn then
    .handler (Env.nameOf d[1]) ((d[6].getArgs[1]?.map (·.getSepArgs)).getD #[])
  else if k == ``saniwaGroup then .group (Env.nameOf d[1])
  else if typeDeclKinds.contains k then .type (Env.declName d)
  else if valueDeclKinds.contains k then .value (Env.declName d)
  else if k == ``saniwaState then .state (d[1].getArgs.toList.map fun line => Env.nameOf line[0])
  else if k == ``saniwaExternal then .external (Env.declName d)
  else .other

def summarize (d : Syntax) : Summary :=
  let calls := callHeads d
  { decl := d
    shape := shapeOf d (calls.map (·.1))
    calls := calls.map fun (h, mayBeCtor) => { key := .fn (Env.nameOf h), ref := h, mayBeCtor }
    events := eventRefs d
    types := typeRefs d
    values := Refs.of d }

def Shape.label? : Shape → Option String
  | .handler e _ => some (Key.handler e).label
  | .state _ => some stateBlockLabel
  | s => s.name?

def failedHandlers (failed : List String) : List String :=
  let head := (Key.handler "").label
  (failed.filter (·.startsWith head)).map fun label => (label.drop head.length).toString

structure Seen where
  has : Key → Bool
  isCtor : String → Bool
  makerOf : String → Option String

def observe : CommandElabM Seen := do
  Env.cacheImportedCtors
  let env ← getEnv
  return {
    has := fun
      | .fn n => Env.builtins.contains n || (Env.externOf env n).isSome ||
          (Env.ruleOf env n).isSome || (Env.transitionOf env n).isSome ||
          (Env.externalOf env n).isSome
      | .eventData e => (Env.eventOf env e).isSome
      | .sealed e => env.contains (Env.subjectName e)
      | .history => !(Env.historyEvents env).isEmpty
      | .handler e => Env.handles env e
      | .group g => (Env.groupOf env g).isSome
      | .type n => ["Int", "Bool"].contains n || env.contains (Env.modelName n) ||
          (Env.eventOf env n).isSome
      | .value n => Env.builtins.contains n || ["true", "false", "None"].contains n ||
          env.contains (Env.modelName n) || (Env.stateFields env).any (·.1 == n) ||
          (Env.groupOf env n).isSome || (Env.eventOf env n).isSome
      | .state => env.contains (Env.modelName "World")
    isCtor := Env.isCtorName env
    makerOf := fun n => (Env.eventOf env n).map (·.maker) }

inductive Stage where
  | announced
  | pending
  | settled
  deriving Inhabited, BEq

structure Entry where
  summary : Summary
  stage : Stage
  deriving Inhabited

structure Queue where
  entries : Array Entry := #[]
  deriving Inhabited

namespace Queue

def size (q : Queue) : Nat := q.entries.size

def announce (q : Queue) (decls : Array Syntax) : Queue :=
  { entries := q.entries ++ decls.map fun d => ⟨summarize d, .announced⟩ }

def enqueue (q : Queue) (id : Nat) : Queue :=
  { entries := q.entries.modify id fun e => { e with stage := .pending } }

def settle (q : Queue) (id : Nat) : Queue :=
  { entries := q.entries.modify id fun e => { e with stage := .settled } }

def idle (q : Queue) : Bool := q.entries.all (·.stage != .pending)

def isPendingName (q : Queue) (name : String) : Bool :=
  q.entries.any fun e => e.stage == .pending && e.summary.shape.name? == some name

private def unsettled (q : Queue) : Array Shape :=
  q.entries.filterMap fun e => if e.stage == .settled then none else some e.summary.shape

private def coming (q : Queue) (key : Key) : Bool :=
  q.unsettled.any (·.provides.contains key)

private def comingEvents (q : Queue) : Array (String × String) :=
  q.unsettled.filterMap fun
    | .event name maker => some (name, maker)
    | _ => none

private def comingHandlers (q : Queue) : Array String :=
  q.unsettled.filterMap fun
    | .handler event _ => some event
    | _ => none

private def declaredNeeds (s : Summary) : Array Need :=
  let types : Array Need := s.types.map fun i =>
    { key := .type (Env.nameOf i), ref := i, untilEnd := true }
  let arguments : List String :=
    if s.decl.getKind == ``saniwaClaim then
      (s.values.filter (·.asArgument)).toList.map (·.name)
    else []
  let values : Array Need := s.values.map fun r =>
    { key := .value r.name, ref := r.stx, mayBeCtor := true, untilEnd := !arguments.contains r.name }
  let state : Array Need := match s.shape with
    | .transition .. | .invariant .. | .action _ | .handler .. =>
      #[{ key := .state, ref := s.decl, untilEnd := true }]
    | .group _ | .other => #[{ key := .state, ref := s.decl }]
    | .rule _ | .event .. | .history | .type _ | .value _ | .state _ | .external _ => #[]
  types ++ values ++ state

def needs (q : Queue) (seen : Seen) (s : Summary) : Array Need :=
  let events := q.comingEvents
  let makerOf (n : String) := seen.makerOf n <|> (events.find? (·.1 == n)).map (·.2)
  let isMaker (maker : String) := match s.shape with
    | .rule r => r == maker
    | _ => false
  let sealedNeeds : Array Need := match s.shape with
    | .event .. => #[]
    | _ => s.events.filterMap fun i => do
      let maker ← makerOf (Env.nameOf i)
      if isMaker maker then none else some { key := .sealed (Env.nameOf i), ref := i }
  let own : Array Need := match s.shape with
    | .rule r => events.filterMap fun (e, maker) =>
      if maker == r then some { key := .eventData e, ref := Env.nameIdent s.decl } else none
    | .transition _ (some apply) =>
      #[{ key := .history, ref := apply }] ++
        q.comingHandlers.map fun e => { key := .handler e, ref := apply }
    | .invariant _ (some happened) => #[{ key := .history, ref := happened }]
    | .handler _ unchanged => unchanged.map fun g => { key := .group (Env.nameOf g), ref := g }
    | .transition _ none | .invariant _ none | .action _ | .event .. | .history | .group _
    | .type _ | .value _ | .state _ | .external _ | .other => #[]
  s.calls ++ sealedNeeds ++ own ++ declaredNeeds s

private def comingCallee (q : Queue) (s : Summary) (key : Key) : Bool :=
  q.unsettled.any fun shape => shape.provides.contains key &&
    (s.decl.getKind == ``saniwaClaim || !(shape matches .transition ..))

def blocking (q : Queue) (seen : Seen) (s : Summary) : Array Need :=
  (q.needs seen s).filter fun n =>
    !seen.has n.key &&
      !(n.mayBeCtor && (s.shape.provides.contains n.key || !q.comingCallee s n.key) &&
        seen.isCtor n.key.label) &&
      (n.key.wait == .untilDefined || n.untilEnd || q.coming n.key)

def next (q : Queue) (seen : Seen) : Option (Nat × Summary) := do
  let id ← q.entries.findIdx? fun e => e.stage == .pending && (q.blocking seen e.summary).isEmpty
  let e ← q.entries[id]?
  return (id, e.summary)

def relax (q : Queue) (seen : Seen) : Option (Nat × Summary × List Key) :=
  (List.range q.size).findSome? fun id => do
    let e ← q.entries[id]?
    guard (e.stage == .pending)
    let missing := (q.blocking seen e.summary).toList.map (·.key)
    guard (!missing.isEmpty && missing.all (·.wait == .weak))
    return (id, e.summary, missing)

def overdue (q : Queue) (seen : Seen) : Option (Nat × Summary) :=
  (List.range q.size).findSome? fun id => do
    let e ← q.entries[id]?
    guard (e.stage == .pending)
    let missing := (q.blocking seen e.summary).toList
    guard (missing.any (·.untilEnd) && missing.all fun n =>
      n.key.wait == .weak || (n.untilEnd && !q.coming n.key))
    return (id, e.summary)

def ctorWaits (q : Queue) (seen : Seen) : List (Nat × Summary × List String) :=
  (List.range q.size).filterMap fun id => do
    let e ← q.entries[id]?
    guard (e.stage == .pending && !e.summary.shape.provides.isEmpty)
    let missing := (q.blocking seen e.summary).toList
    guard (!missing.isEmpty && missing.all fun n => n.mayBeCtor && seen.isCtor n.key.label)
    return (id, e.summary, missing.map (·.key.label))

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
  | .type n | .value n => .fn n
  | k => k

private def ownKeys (shape : Shape) : List Key :=
  match shape.name? with
  | some n => [.fn n]
  | none => shape.provides.map target

private def spread (rows : List (Summary × List Need)) : Nat → List Key → List Key
  | 0, broken => broken
  | fuel + 1, broken =>
    spread rows fuel <| rows.foldl (init := broken) fun broken (s, missing) =>
      if missing.any (fun n => broken.contains (target n.key)) then broken ++ ownKeys s.shape
      else broken

private def reachable (next : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, found => found
  | fuel + 1, found =>
    let new := ((found.flatMap next).filter (!found.contains ·)).eraseDups
    if new.isEmpty then found else reachable next fuel (found ++ new)

def Queue.waiting (q : Queue) : List Summary :=
  q.entries.toList.filterMap fun e => if e.stage == .pending then some e.summary else none

def Queue.makers (q : Queue) : List (String × Syntax × String) :=
  q.entries.toList.filterMap fun e => match e.summary.shape with
    | .event name maker => some (name, e.summary.decl[6], maker)
    | _ => none

def Queue.leftovers (q : Queue) (seen : Seen) (failed : List String) : List Stuck :=
  let pending := q.entries.toList.filter (·.stage == .pending)
  let waiting := pending.filterMap (·.summary.shape.name?)
  let rows := pending.map fun e =>
    (e.summary, (q.blocking seen e.summary).toList.filter (·.key.wait != .weak))
  let unknown (n : Need) : Bool :=
    n.key.wait == .untilDefined && !waiting.contains n.key.label && !failed.contains n.key.label
  let origins := rows.flatMap fun (s, missing) =>
    if missing.any unknown then ownKeys s.shape else []
  let broken := spread rows rows.length (failed.map .fn ++ origins)
  let makerOf (n : String) :=
    seen.makerOf n <|> (q.comingEvents.find? (·.1 == n)).map (·.2)
  let provides (t : Summary) (n : Need) : Bool :=
    (ownKeys t.shape).contains (target n.key) || match n.key with
      | .sealed e => t.shape.name?.isSome && makerOf e == t.shape.name?
      | _ => false
  let dependencies (i : Nat) : List Nat :=
    match rows[i]? with
    | some (_, missing) => (List.range rows.length).filter fun j =>
        (rows[j]?).any fun (t, _) => missing.any (provides t)
    | none => []
  let label (n : Need) : String :=
    if rows.any (fun (t, _) => (t.shape matches .state _) && provides t n) then stateBlockLabel
    else n.key.label
  rows.zipIdx.flatMap fun ((s, missing), i) =>
    match missing.filter unknown with
    | [] =>
      let recursive := [Stuck.recursive (Env.nameIdent s.decl)]
      match missing.find? fun n => broken.contains (target n.key) with
      | some n => [.broken n.ref (label n)]
      | none =>
        if (reachable dependencies rows.length (dependencies i)).contains i then recursive
        else match missing.find? fun n => rows.any fun (t, _) => provides t n with
          | some n => [.broken n.ref (label n)]
          | none => recursive
    | found => found.map fun n => match seen.makerOf n.key.label with
      | some maker => .noMaker n.ref n.key.label maker
      | none => .undefined n.ref n.key.label

end Saniwa.Deps
