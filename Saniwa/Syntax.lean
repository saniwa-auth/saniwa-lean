import Saniwa.Layout
import Saniwa.Deps
import Saniwa.ToCore
import Saniwa.Emit
import Saniwa.Ir
import Saniwa.ToCore.Sources
open Lean Elab Command Parser

namespace Saniwa

open Saniwa.Env (modelName subjectName builtins idText atomText nameOf nameIdent declName)

structure Local where
  queue : Deps.Queue := {}
  failed : List String := []
  unparsed : Bool := false
  marks : Array (String × Syntax) := #[]
  bases : Array (String × Syntax) := #[]
  reserved : List String := []
  used : List String := []
  variables : List (String × String) := []
  constants : List (String × String) := []
  deriving Inhabited

initialize localExt : EnvExtension Local ← registerEnvExtension (pure {})

def modifyLocal (f : Local → Local) : CommandElabM Unit :=
  modifyEnv fun env => localExt.modifyState env f

def getLocal : CommandElabM Local := return localExt.getState (← getEnv)

def modifyQueue (f : Deps.Queue → Deps.Queue) : CommandElabM Unit :=
  modifyLocal fun l => { l with queue := f l.queue }

def addEntry (e : Entry) : CommandElabM Unit :=
  modifyEnv fun env => entryExt.addEntry env e

def claimName (d : Syntax) : String := d[1].isStrLit?.getD ""
def claimRoot (title : String) : Name := .str `Claim title

def isNamed (d : Syntax) : Bool :=
  ![``saniwaBasisDecl, ``saniwaClaim, ``saniwaHistory, ``saniwaGroup, ``saniwaOn,
    ``saniwaState].contains d.getKind && !isSourceKind d.getKind

partial def nodesOf (stx : Syntax) (p : Syntax → Bool) : Array Syntax :=
  let here := if p stx then #[stx] else #[]
  stx.getArgs.foldl (fun acc a => acc ++ nodesOf a p) here

def treatmentJson (kind : String) (reason : Option String) : Json :=
  Json.mkObj <| [("kind", Json.str kind)] ++ (reason.map fun r => ("reason", Json.str r)).toList

def elabBasisDecl (d : Syntax) : CommandElabM Unit := do
  let id := idText d[1]
  let title := d[2].isStrLit?.getD ""
  if title.isEmpty then logErrorAt d[2] "the basis title is empty"
  let mut items : Array Json := #[]
  for item in d[3].getArgs do
    let kw := atomText item[0]
    let isDecision := kw == "decision"
    let idKind : IdKind := if isDecision then .decision else .requirement
    let env ← getEnv
    let refs := if item[1].getKind == `null then item[1].getArgs else #[item[1]]
    let mut reason : Option String := none
    if kw == "partial" || kw == "stricter" then
      reason := item[2].getArgs[1]?.bind (·.isStrLit?)
      if (reason.getD "").isEmpty then
        logErrorAt item[1] s!"\"{kw}\" needs a reason. Write because \"...\" after the ID"
    for r in refs do
      let rid := idText r
      if let some problem := idProblem env idKind rid then logErrorAt r problem
      items := items.push <| if isDecision
        then Json.mkObj [("kind", "decision"), ("id", rid)]
        else Json.mkObj [("kind", "requirement"), ("id", rid), ("treatment",
          treatmentJson (if kw == "applies" then "asRequired" else if kw == "partial" then "partial"
            else "stricter") reason)]
  addEntry (.basis id (Json.mkObj [("id", id), ("title", title), ("basis", Json.arr items)]))

private def requireUnclaimed (d : Core.Decl) : CommandElabM Unit := do
  let declared : List (String × Syntax) := match d with
    | .valueDecl v => [(v.name, nameIdent v.ref)]
    | .state _ vars => vars.toList.map fun v => (v.name, v.ref)
    | _ => []
  let l ← getLocal
  for (name, ref) in declared do
    if let some (_, title) := l.variables.find? (·.1 == name) then
      throwErrorAt ref
        s!"the claim \"{title}\" uses {name} as one of its variables. Declare {name} before the claim"
    if d matches .state .. then
      if let some (_, title) := l.constants.find? (·.1 == name) then
        throwErrorAt ref
          s!"the claim \"{title}\" uses {name} as a constant. Declare {name} before the claim"

def register (core : Core.Decl) (claimConstants : List String) : CommandElabM Bool := do
  requireUnclaimed core
  let done ← Emit.decl core
  if done then
    Env.register core
    if let .claim _ title _ _ vars .. := core then
      modifyLocal fun l =>
        { l with
          variables := vars.toList.map (fun v => (v.name, title)) ++ l.variables
          constants := claimConstants.map (·, title) ++ l.constants }
  return done

def request (id : Nat) (forced : Bool := false) : CommandElabM ToCore.Request := do
  let l ← getLocal
  let some e := l.queue.entries[id]? | throwError "internal error: unknown declaration"
  return {
    decl := e.decl, outlook := l.queue.outlook id forced, failed := l.failed
    failedHandlers := Deps.failedHandlers l.failed }

def process (id : Nat) (forced : Bool := false) : CommandElabM Unit := do
  let some e := (← getLocal).queue.entries[id]? | return
  let waiting ← IO.mkRef (none : Option Awaited)
  let done ← IO.mkRef false
  withLogging (withRef e.decl do
    match ← ToCore.attempt (← request id forced) with
    | .waiting needed => waiting.set (some needed)
    | .done core claimConstants => done.set (← register core claimConstants))
  if let some needed ← waiting.get then modifyQueue (·.park id needed)
  else
    unless ← done.get do
      if let some label := e.shape.label? then
        modifyLocal fun l => { l with failed := label :: l.failed }
    modifyQueue (·.settle id)

-- A handwritten definition can appear between two declarations, so no declaration announces it.
def wakeDefined : CommandElabM Unit := do
  let env ← getEnv
  let found := (← getLocal).queue.waiters.keys.filter (·.isDefined env)
  unless found.isEmpty do modifyQueue (found.foldl Deps.Queue.wake)

partial def drain : CommandElabM Unit := do
  Env.cacheImportedCtors
  wakeDefined
  let some id := (← getLocal).queue.ready.min? | return
  process id
  drain

def announce (decls : Array Syntax) : CommandElabM Nat := do
  let first := (← getLocal).queue.size
  modifyQueue (·.announce decls)
  return first

def admit (d : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  checkDeclLayout d
  if d.getKind == ``saniwaBasisDecl then
    let id := idText d[1]
    if (registry env).bases.contains id then
      throwErrorAt d[1] s!"duplicate basis: {id}"
    modifyLocal fun l => { l with bases := l.bases.push (id, d[1]) }
    elabBasisDecl d
    return
  if isSourceKind d.getKind then
    Env.register (.source (← ToCore.source d))
    return
  for m in nodesOf d (·.getKind == ``saniwaMark) do
    modifyLocal fun l => { l with marks := l.marks.push (idText m[1], m[1]) }
  if isNamed d then
    let name := declName d
    let ref := nameIdent d
    if ref.getId.components.length != 1 then throwErrorAt ref "a name cannot contain \".\""
    let declared := (Env.typeDeclOf env name).isSome || (Env.valueOf env name).isSome ||
      (Env.externalOf env name).isSome
    let usesProvided := d.getKind == ``saniwaDuration && name == "Duration"
    if !declared && !usesProvided &&
        (env.contains (modelName name) || builtins.contains name) then
      throwErrorAt ref s!"{name} cannot be used, because it is the name of a provided definition"
    let l ← getLocal
    if declared || l.queue.isPendingName name || l.reserved.contains name ||
        env.contains (subjectName name) || (Env.eventOf env name).isSome then
      throwErrorAt ref s!"duplicate name: {name}"
  else if d.getKind == ``saniwaClaim && env.contains (claimRoot (claimName d)) then
    throwErrorAt d[1] "duplicate claim title"

def submit (id : Nat) (d : Syntax) : CommandElabM Unit := do
  try admit d
  catch e =>
    modifyQueue (·.settle id)
    throw e
  if d.getKind == ``saniwaBasisDecl || isSourceKind d.getKind then modifyQueue (·.settle id)
  else
    modifyQueue (·.enqueue id)
    drain

private def needsOf (id : Nat) : CommandElabM (List Awaited) := do
  let found ← ToCore.survey (← request id)
  let blocked := (← getLocal).queue.entries[id]?.bind (·.blocked)
  return found.toList ++ blocked.toList

private def findParked (accept : Nat → Awaited → CommandElabM Bool) : CommandElabM (Option Nat) := do
  let q := (← getLocal).queue
  q.pending.findM? fun id => do
    let some blocked := q.entries[id]?.bind (·.blocked) | return false
    accept id blocked

private def noLongerWaits (id : Nat) (blocked : Awaited) : CommandElabM Bool :=
  return !((← getLocal).queue.outlook id false).waits (← getEnv) blocked

private def waitsOnlyForHandlers (id : Nat) (blocked : Awaited) : CommandElabM Bool := do
  unless blocked.key.weak do return false
  return (← needsOf id).all (·.key.weak)

private def overdue (id : Nat) (blocked : Awaited) : CommandElabM Bool := do
  let coming := ((← getLocal).queue.outlook id false).coming
  let late (a : Awaited) : Bool := a.key.weak || (a.untilEnd && !coming a.key)
  unless late blocked do return false
  return (← needsOf id).all late

partial def relax : CommandElabM Unit := do
  drain
  if let some id ← findParked noLongerWaits then process id
  else if let some id ← findParked waitsOnlyForHandlers then
    let dropped := (← needsOf id).map (·.key.label)
    modifyLocal fun l => { l with failed := dropped ++ l.failed }
    process id
  else
    let some id ← findParked overdue | return
    process id (forced := true)
  relax

def unsealed (l : Local) : CommandElabM (List (String × Syntax × String)) := do
  let env ← getEnv
  let waiting := l.queue.waiting.filterMap (·.shape.name?)
  return l.queue.makers.filter fun (event, _, maker) =>
    (Env.eventOf env event).isSome && !env.contains (subjectName event) &&
      !waiting.contains maker && !l.failed.contains maker

private def noMaker (event : String) (ref : Syntax) (maker : String) : String :=
  (Deps.Stuck.noMaker ref event maker).message

private def stuckDeclarations : CommandElabM (List Deps.Stuck) := do
  let l ← getLocal
  let rows ← l.queue.pending.filterMapM fun id => do
    let some e := l.queue.entries[id]? | return none
    return some (e, ← needsOf id)
  let env ← getEnv
  return Deps.leftovers rows (fun n => (Env.eventOf env n).map (·.maker))
    (fun n => (l.queue.events.find? (·.2.1 == n)).map (·.2.2)) l.failed

def finish : CommandElabM Local := do
  relax
  let l ← getLocal
  let stuck ← stuckDeclarations
  for s in stuck do
    logErrorAt s.ref s.message
  let reported := stuck.filterMap fun
    | .noMaker _ event _ => some event
    | _ => none
  for (event, ref, maker) in ← unsealed l do
    unless reported.contains event do logErrorAt ref (noMaker event ref maker)
  let registered := (registry (← getEnv)).bases
  for (id, stx) in l.marks do
    unless l.bases.any (·.1 == id) || registered.contains id do
      logErrorAt stx s!"constraint ID without a basis: {id}"
  unless l.unparsed do
    for (id, stx) in l.bases do
      unless l.marks.any (·.1 == id) || l.used.contains id do
        logErrorAt stx s!"no rule uses this basis: {id}"
  modifyLocal fun _ => {}
  return l

def reportClashes : CommandElabM Unit := do
  for message in Env.clashes (← getEnv) do logError message

def separately (load : CommandElabM Local) : CommandElabM Unit := do
  let outer ← getLocal
  modifyLocal fun _ => {
    failed := outer.failed
    variables := outer.variables
    constants := outer.constants
    reserved := outer.queue.waiting.filterMap (·.shape.name?) ++ outer.reserved
    used := outer.marks.toList.map (·.1) ++ outer.used }
  try
    let inner ← load
    modifyLocal fun _ =>
      { outer with
        failed := inner.failed
        variables := inner.variables
        constants := inner.constants
        used := inner.marks.toList.map (·.1) ++ outer.used }
  catch e =>
    modifyLocal fun _ => outer
    throw e
  reportClashes
  modifyQueue (·.wakeAll)
  drain

syntax (name := saniwaCommand) saniwaDecl : command

def markUnparsed (name : Option String) : CommandElabM Unit :=
  modifyLocal fun l => { l with unparsed := true, failed := name.toList ++ l.failed }

@[command_elab saniwaCommand] def elabSaniwa : CommandElab := fun stx => do
  let d := stx[0]
  if d.hasMissing then
    markUnparsed <|
      if isNamed d && (nameIdent d).isIdent then some (declName d)
      else if d.getKind == ``saniwaState then some stateBlockLabel
      else if d.getKind == ``saniwaOn && d[1].isIdent then some (Key.handler (nameOf d[1])).label
      else none
  else submit (← announce #[d]) d

initialize addLinter {
  name := `saniwaFinish
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.eoi then
      let l ← getLocal
      unless l.queue.size == 0 && l.marks.isEmpty && l.bases.isEmpty do
        discard finish
        reportClashes }

def resolveRefs (bases : Std.HashMap String Json) : Nat → Json → Json
  | 0, j => j
  | fuel + 1, j => match j with
    | .obj kvs => match kvs.get? "$ref" with
      | some (.str id) => bases[id]?.getD j
      | _ => Json.mkObj (kvs.toList.map fun (k, v) => (k, resolveRefs bases fuel v))
    | .arr a => .arr (a.map (resolveRefs bases fuel))
    | _ => j

private partial def openRefs : Json → List String
  | .obj kvs => match kvs.get? "$ref" with
    | some (.str id) => [id]
    | _ => kvs.toList.flatMap fun (_, v) => openRefs v
  | .arr a => a.toList.flatMap openRefs
  | _ => []

private def describeWaiting (e : Deps.Entry) : String :=
  match e.shape.label? with
  | some label => label
  | none =>
    if e.decl.getKind == ``saniwaClaim then s!"claim \"{claimName e.decl}\""
    else atomText e.decl[0]

private def requireNothingWaiting (refusal : String) : CommandElabM Unit := do
  let waiting := (← getLocal).queue.waiting
  unless waiting.isEmpty do
    throwError "{refusal}, because these declarations are still waiting: {", ".intercalate (waiting.map describeWaiting)}"

elab "#saniwa_ir " path:str : command => do
  let refusal := "the intermediate representation cannot be written"
  requireNothingWaiting refusal
  for (event, ref, maker) in ← unsealed (← getLocal) do
    throwError "{refusal}, because {noMaker event ref maker}"
  let env ← getEnv
  if let message :: _ := Env.clashes env then throwError "{refusal}, because of a {message}"
  let bases := (registry env).bases
  match Ir.lower ((Env.stateFields env).map (·.1)) (Env.coreDecls env).toArray with
  | .error names =>
    throwError "the intermediate representation cannot express these declarations: {", ".intercalate names}"
  | .ok json =>
    let resolved := resolveRefs bases 1000 json
    let missing := (openRefs resolved).eraseDups
    unless missing.isEmpty do
      throwError "{refusal}, because no basis is declared for: {", ".intercalate missing}"
    IO.FS.writeFile path.getString resolved.pretty
    let omitted := Ir.omitted (Env.coreDecls env)
    unless omitted.isEmpty do
      logInfo s!"the intermediate representation does not include these declarations: {", ".intercalate omitted}"

private def reachableTheorems (env : Environment) : List TheoremVal :=
  let imported := (env.header.moduleNames.zip env.header.moduleData).toList.flatMap
    fun (name, data) =>
      if [`Init, `Std, `Lean, `Lake].contains name.getRoot then [] else data.constants.toList
  (env.constants.map₂.toList.map (·.2) ++ imported).filterMap fun
    | .thmInfo t => some t
    | _ => none

elab "#check_claims" : command => do
  requireNothingWaiting "the claims cannot be checked"
  let env ← getEnv
  let theorems := reachableTheorems env
  for d in Env.coreDecls env do
    if let .claim _ name external .. := d then
      let claim := claimRoot name
      let proofs := theorems.filterMap fun t =>
        if t.type == .const claim [] then some t.name else none
      let checked ← (proofs.toArray.qsort Name.lt).mapM fun p => do
        let used ← liftCoreM (collectAxioms p)
        let extra := used.filter (![``propext, ``Quot.sound, ``Classical.choice].contains ·)
        return (p, used, extra)
      if let some (p, used, _) := checked.find? (·.2.2.isEmpty) then
        logInfo s!"proved: {name} ({p}, axioms: {used})"
      else if let some (_, _, extra) := checked.find? (!·.2.1.contains ``sorryAx) then
        logError s!"the proof uses non-standard axioms: {name} {extra}"
      else if !checked.isEmpty then logError s!"the proof uses sorry: {name}"
      else if external then logError s!"a claim declared \"external\" has no proof: {name}"
      else logInfo s!"not proved: {name}"

end Saniwa
