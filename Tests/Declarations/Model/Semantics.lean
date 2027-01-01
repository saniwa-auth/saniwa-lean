import Tests.Declarations.Model.Lending
import Tests.Declarations.Model.Eval

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

private def model : Json := (Json.parse lending).toOption.getD .null

class ToValue (α : Type) where
  toValue : α → Eval.Value

export ToValue (toValue)

private unsafe def elementsImpl {α : Type} (s : Saniwa.Model.Set α) : List α := unsafeCast s

@[implemented_by elementsImpl]
private opaque elements {α : Type} (s : Saniwa.Model.Set α) : List α

private unsafe def entriesImpl {κ ν : Type} (m : Saniwa.Model.Map κ ν) : List (κ × ν) :=
  unsafeCast m

@[implemented_by entriesImpl]
private opaque entries {κ ν : Type} (m : Saniwa.Model.Map κ ν) : List (κ × ν)

instance : ToValue Bool := ⟨.bool⟩
instance : ToValue Int := ⟨.int⟩
instance : ToValue Duration := ⟨fun d => .duration d.seconds⟩
instance : ToValue ReaderId := ⟨fun x => .text x.value⟩
instance : ToValue CopyId := ⟨fun x => .text x.value⟩
instance : ToValue TicketId := ⟨fun x => .text x.value⟩
instance : ToValue ShelfCode := ⟨fun x => .text x.value⟩
instance : ToValue HomePage := ⟨fun x => .text x.value⟩
instance : ToValue Remark := ⟨fun x => .text x.value⟩

instance {α : Type} [ToValue α] : ToValue (Option α) := ⟨fun o => .option (o.map toValue)⟩

instance {α : Type} [ToValue α] : ToValue (Saniwa.Model.Set α) :=
  ⟨fun s => .mkSet ((elements s).map toValue)⟩

instance {κ ν : Type} [ToValue κ] [ToValue ν] : ToValue (Saniwa.Model.Map κ ν) :=
  ⟨fun m => .mkMap .null ((entries m).map fun (k, v) => (toValue k, toValue v))⟩

instance {ε α : Type} [ToValue ε] [ToValue α] : ToValue (Except ε α) := ⟨fun
  | .ok v => .result true (toValue v)
  | .error e => .result false (toValue e)⟩

instance : ToValue Condition := ⟨fun
  | .Good => .variant "Condition" "Good" none
  | .Worn => .variant "Condition" "Worn" none⟩

instance : ToValue LoanError := ⟨fun
  | .Unavailable => .variant "LoanError" "Unavailable" none
  | .Limit => .variant "LoanError" "Limit" none
  | .Held => .variant "LoanError" "Held" none⟩

instance : ToValue CopyState := ⟨fun
  | .Available => .variant "CopyState" "Available" none
  | .Borrowed r => .variant "CopyState" "Borrowed" (some (toValue r))⟩

instance : ToValue Place := ⟨fun
  | .Shelved code => .variant "Place" "Shelved" (some (toValue code))
  | .Cart => .variant "Place" "Cart" none⟩

instance : ToValue Desk := ⟨fun ⟨isOpen, hours⟩ =>
  .mkRecord "Desk" [("isOpen", toValue isOpen), ("hours", toValue hours)]⟩

instance : ToValue Slot := ⟨fun
  | .Filled desk => .variant "Slot" "Filled" (some (toValue desk))
  | .Empty => .variant "Slot" "Empty" none⟩

instance : ToValue Copy := ⟨fun ⟨state, condition, place, visits, lost, remark, rest, tags, marks⟩ =>
  .mkRecord "Copy"
    [("state", toValue state), ("condition", toValue condition), ("place", toValue place),
      ("visits", toValue visits), ("lost", toValue lost), ("remark", toValue remark),
      ("rest", toValue rest), ("tags", toValue tags), ("marks", toValue marks)]⟩

instance : ToValue Subject.CopyLent := ⟨fun e =>
  .mkRecord "CopyLent"
    [("copy", toValue (Subject.CopyLent.copy e)), ("reader", toValue (Subject.CopyLent.reader e)),
      ("at", toValue (Subject.CopyLent.«at» e))]⟩

instance : ToValue Subject.LendRefused := ⟨fun e =>
  .mkRecord "LendRefused" [("reader", toValue (Subject.LendRefused.reader e))]⟩

instance : ToValue Subject.ReaderChecked := ⟨fun e =>
  .mkRecord "ReaderChecked"
    [("reader", toValue (Subject.ReaderChecked.reader e)),
      ("at", toValue (Subject.ReaderChecked.«at» e))]⟩

instance {ε α β : Type} [ToValue ε] [ToValue α] [ToValue β] : ToValue (Outcome ε α β) := ⟨fun
  | .ok v => .result true (toValue v)
  | .failed e => .result false (toValue e)
  | .recorded e event => .recorded (toValue e) (toValue event)⟩

private def storeOf (w : World) (log : Subject.History) : Eval.Store :=
  let ⟨copies, readers, tickets, clock, due, loans, refusals, flagged, latest, desk, home⟩ := w
  let ⟨lent, refused⟩ := log
  { state :=
      [("copies", toValue copies), ("readers", toValue readers), ("tickets", toValue tickets),
        ("clock", toValue clock), ("due", toValue due), ("loans", toValue loans),
        ("refusals", toValue refusals), ("flagged", toValue flagged), ("latest", toValue latest),
        ("desk", toValue desk), ("home", toValue home)]
    history := [("CopyLent", toValue lent), ("LendRefused", toValue refused)] }

private def shown (store : Eval.Store) : String :=
  let bindings (items : List (String × Eval.Value)) : String :=
    ", ".intercalate <| (items.toArray.qsort fun a b => a.1 < b.1).toList.map
      fun (n, v) => s!"{n}={v.key}"
  s!"state [{bindings store.state}] history [{bindings store.history}]"

private structure Case where
  label : String
  expected : String
  actual : Except String String
  happens : Bool := true

private def valueCase {α : Type} [ToValue α] (label : String) (expected : α)
    (actual : Except String Eval.Value) : Case :=
  { label, expected := (toValue expected).key, actual := actual.map Eval.Value.key }

private def stepCase (label : String) (expected : Option (World × Subject.History))
    (actual : Except String (Option Eval.Store)) : Case :=
  let none_ := "does not happen"
  { label, happens := expected.isSome,
    expected := (expected.map fun (w, log) => shown (storeOf w log)).getD none_,
    actual := actual.map fun found => (found.map shown).getD none_ }

private def differing (cases : List Case) : List Case :=
  cases.filter fun c => c.actual.toOption != some c.expected

private def agree (name : String) (cases : List Case) : IO Unit := do
  if cases.isEmpty then throw (IO.userError s!"{name}: nothing was compared")
  let wrong := differing cases
  unless wrong.isEmpty do
    let lines := (wrong.take 3).map fun c =>
      let actual := match c.actual with
        | .ok v => v
        | .error e => s!"error: {e}"
      s!"{c.label}\n  Lean {c.expected}\n  IR   {actual}"
    throw <| IO.userError <|
      s!"{name}: {wrong.length} of {cases.length} cases differ\n{"\n".intercalate lines}"

private def exercise (name : String) (cases : List Case) : IO Unit := do
  agree name cases
  unless cases.any (·.happens) && cases.any (!·.happens) do
    throw <| IO.userError s!"{name}: the cases do not include both outcomes"

private def c1 : CopyId := ⟨"c1"⟩
private def c2 : CopyId := ⟨"c2"⟩
private def c9 : CopyId := ⟨"c9"⟩
private def ann : ReaderId := ⟨"ann"⟩
private def bob : ReaderId := ⟨"bob"⟩
private def carol : ReaderId := ⟨"carol"⟩
private def clerk : ReaderId := ⟨"staff"⟩
private def t1 : TicketId := ⟨"t1"⟩
private def t9 : TicketId := ⟨"t9"⟩

private def copyIds : List CopyId := [c1, c2, c9]
private def readerIds : List ReaderId := [ann, bob, clerk, carol, ⟨""⟩]
private def conditions_ : List Condition := [.Good, .Worn]

private def plain : Copy :=
  { state := .Available, condition := .Good, place := .Cart, visits := 0, lost := false,
    remark := none, rest := ⟨0⟩, tags := .ofList [], marks := .ofList [] }

private def lentTo (reader : ReaderId) : Copy :=
  { plain with
    state := .Borrowed reader, condition := .Worn, place := .Shelved ⟨"A-1"⟩, visits := 2,
    remark := some ⟨"note"⟩, rest := ⟨4⟩, tags := .ofList [⟨"A-1"⟩],
    marks := .ofList [(ann, 5)] }

private def sampleCopies : List Copy :=
  [plain, lentTo bob, lentTo ann, { plain with condition := .Worn }, { plain with lost := true },
    { lentTo ann with lost := true, condition := .Good },
    { plain with tags := .ofList [⟨"Z-9"⟩, ⟨"B-2"⟩], visits := 7 }]

private def copyStates : List CopyState := [.Available, .Borrowed ann, .Borrowed bob]

private def shelf (copies : List (CopyId × Copy)) (readers : List ReaderId)
    (loans : List (CopyId × ReaderId) := []) : World :=
  { World.initial with
    copies := .ofList copies, readers := .ofList readers, loans := .ofList loans,
    tickets := .ofList [t1] }

private def worlds : List World :=
  [ World.initial,
    shelf [(c1, plain), (c2, lentTo bob)] [ann, bob] [(c2, bob)],
    { shelf [(c1, lentTo ann), (c2, { plain with condition := .Worn })] [ann, clerk] [(c1, ann)] with
      clock := 1, flagged := .ofList [c2], latest := some c1,
      desk := { isOpen := false, hours := 2 } },
    { shelf [(c1, { plain with lost := true })] [bob] [(c9, ann)] with
      clock := 2, latest := some c2, refusals := .ofList [bob] },
    { shelf [(c1, { lentTo bob with lost := true })] [] [(c1, bob)] with
      clock := -1, refusals := .ofList [ann] },
    { shelf [(c1, plain), (c2, plain)] [ann, bob] [(c1, ann)] with
      clock := 3, latest := some c1, due := .ofList [(c1, 9)] },
    { shelf [(c1, plain), (c2, lentTo clerk)] [ann, bob, clerk] [(c2, clerk)] with clock := 5 },
    shelf [(c1, plain)] [⟨""⟩, ann] ]

private def lendWith (copy : Copy) (id : CopyId) (used now : Int) (checked : Subject.ReaderChecked) :
    Option (Outcome LoanError Subject.CopyLent Subject.LendRefused) :=
  if h : used ≥ 0 ∧ used ≤ 9 then
    if k : checked.«at» = now then some (Subject.lend copy id used now checked h k) else none
  else none

private def lentEvents : List Subject.CopyLent :=
  (Subject.checkReader ann (.ofList [ann]) 0).toList.filterMap fun checked =>
    match lendWith plain c1 0 0 checked with
    | some (.ok event) => some event
    | _ => none

private def refusedEvents : List Subject.LendRefused :=
  (Subject.checkReader bob (.ofList [bob]) 0).toList.filterMap fun checked =>
    match lendWith plain c1 1 0 checked with
    | some (.recorded _ event) => some event
    | _ => none

#guard lentEvents.length == 1 && refusedEvents.length == 1

private def histories : List Subject.History :=
  [ { CopyLent := .ofList [], LendRefused := .ofList [] },
    { CopyLent := .ofList lentEvents, LendRefused := .ofList refusedEvents } ]

private def starts : List (World × Subject.History) :=
  worlds.flatMap fun w => histories.map fun log => (w, log)

private def kept (log : Subject.History) (step : Option World) :
    Option (World × Subject.History) :=
  step.map (·, log)

private def usages : List Int := [-1, 0, 1, 2, 9, 10]

private def hookless {α : Type} : α → World → World → Option World := fun _ _ post => some post

private structure Op where
  name : String
  args : String
  lean : World → Subject.History → Option (World × Subject.History)
  ir : Eval.Store → Except String (Option Eval.Store)

private def transitionOp (name : String) (args : List Eval.Value)
    (lean : World → Subject.History → Option (World × Subject.History)) : Op :=
  { name, args := " ".intercalate (args.map Eval.Value.key), lean,
    ir := fun store => Eval.transition model name store args }

private def actionOp (name : String) (picks : List Eval.Value)
    (lean : World → Subject.History → Option (World × Subject.History)) : Op :=
  { name, args := " ".intercalate (picks.map Eval.Value.key), lean,
    ir := fun store => Eval.action model name store picks }

private def transitions : List (String × List Op) :=
  [ ("enrol", readerIds.map fun r => transitionOp "enrol" [toValue r] fun w log =>
      kept log (Subject.enrol r w)),
    ("returnCopy", copyIds.map fun id => transitionOp "returnCopy" [toValue id] fun w log =>
      kept log (Subject.returnCopy id hookless w)),
    ("relay", copyIds.map fun id => transitionOp "relay" [toValue id] fun w log =>
      kept log (Subject.relay id w)),
    ("inspect", copyIds.flatMap fun id => conditions_.map fun c =>
      transitionOp "inspect" [toValue id, toValue c] fun w log => kept log (Subject.inspect id c w)),
    ("reshelve", copyIds.map fun id => transitionOp "reshelve" [toValue id] fun w log =>
      kept log (Subject.reshelve id w)),
    ("noteCopy", copyIds.map fun id => transitionOp "noteCopy" [toValue id] fun w log =>
      kept log (Subject.noteCopy id w)),
    ("shelveCopy", copyIds.map fun id => transitionOp "shelveCopy" [toValue id] fun w log =>
      kept log (Subject.shelveCopy id w)),
    ("tidy", [transitionOp "tidy" [] fun w log => kept log (Subject.tidy w)]),
    ("checkOut", copyIds.flatMap fun id => readerIds.flatMap fun r => usages.map fun used =>
      transitionOp "checkOut" [toValue id, toValue r, toValue used] fun w log =>
        Subject.checkOut id r used w log) ]

private def actions : List (String × List Op) :=
  [ ("join", readerIds.map fun r => actionOp "join" [toValue r] fun w log =>
      kept log (Subject.join r w)),
    ("bringBack", copyIds.map fun id => actionOp "bringBack" [toValue id] fun w log =>
      kept log (Subject.bringBack id w)),
    ("bringBackQuietly", copyIds.map fun id => actionOp "bringBackQuietly" [toValue id] fun w log =>
      kept log (Subject.bringBackQuietly id w)),
    ("borrow", copyIds.flatMap fun id => readerIds.flatMap fun r => [t1, t9].flatMap fun t =>
      [(0 : Int), 1, 2].map fun used =>
        actionOp "borrow" [toValue id, toValue r, toValue t, toValue used] fun w log =>
          Subject.borrow id r t used w log),
    ("spoil", copyIds.map fun id => actionOp "spoil" [toValue id] fun w log =>
      kept log (Subject.spoil id w)),
    ("closeDesk", [actionOp "closeDesk" [] fun w log => kept log (Subject.closeDesk w)]),
    ("sweep", [actionOp "sweep" [] fun w log => kept log (Subject.sweep w)]),
    ("reclaim", copyIds.map fun id => actionOp "reclaim" [toValue id] fun w log =>
      kept log (Subject.reclaim id w)),
    ("look", copyIds.map fun id => actionOp "look" [toValue id] fun w log =>
      kept log (Subject.look id w)),
    ("shelve", copyIds.map fun id => actionOp "shelve" [toValue id] fun w log =>
      kept log (Subject.shelve id w)) ]

private def states : List (World × Subject.History) :=
  let reached := starts.flatMap fun (w, log) =>
    actions.flatMap fun (_, ops) => ops.filterMap fun op => op.lean w log
  let all := starts ++ reached
  let unique := all.foldl (init := (({} : Std.HashSet String), #[])) fun (seen, found) (w, log) =>
    let key := shown (storeOf w log)
    if seen.contains key then (seen, found) else (seen.insert key, found.push (w, log))
  unique.2.toList

private def operationCases (ops : List Op) : List Case :=
  states.flatMap fun (w, log) => ops.map fun op =>
    stepCase s!"{op.name} {op.args} from {shown (storeOf w log)}" (op.lean w log)
      (op.ir (storeOf w log))

private def compareOperations (all : List (String × List Op)) : IO Unit :=
  all.forM fun (name, ops) =>
    if name == "enrol" then agree name (operationCases ops)
    else exercise name (operationCases ops)

private def invariants :
    List (String × (World → Subject.History → Bool)) :=
  [ ("loansAreBorrowed", fun w _ => Subject.loansAreBorrowed w),
    ("lentReadersKnown", Subject.lentReadersKnown),
    ("refusedAreNoted", Subject.refusedAreNoted) ]

private def invariantCases (name : String) (lean : World → Subject.History → Bool) : List Case :=
  states.map fun (w, log) =>
    { valueCase s!"{name} in {shown (storeOf w log)}" (lean w log)
        ((Eval.invariant model name (storeOf w log)).map .bool) with
      happens := lean w log }

private def compareInvariants : IO Unit :=
  invariants.forM fun (name, lean) => exercise name (invariantCases name lean)

private def call (name : String) (args : List Eval.Value) : Except String Eval.Value :=
  Eval.call model name args

private def rule {α : Type} [ToValue α] (name : String) (args : List Eval.Value) (expected : α) :
    Case :=
  valueCase s!"{name} {" ".intercalate (args.map Eval.Value.key)}" expected (call name args)

private def numbers : List Int := [-3, -1, 0, 1, 2, 3, 5, 9, 10]
private def durations : List Duration := [⟨0⟩, ⟨1⟩, ⟨3⟩]
private def copySets : List (Saniwa.Model.Set CopyId) :=
  [[], [c1], [c2], [c1, c2], [c9]].map .ofList

private def reads {ν : Type} [ToValue ν] [Inhabited ν] (name : String) (value : ν)
    (lean : Saniwa.Model.Map CopyId ν → CopyId → ν) : List Case :=
  [Saniwa.Model.Map.ofList [], .ofList [(c1, value)]].flatMap fun found => copyIds.map fun id =>
    rule name [toValue found, toValue id] (lean found id)

private def readCases : List (String × List Case) :=
  [ ("copyAt", reads "copyAt" (lentTo ann) Subject.copyAt),
    ("slotAt", reads "slotAt" Slot.Empty Subject.slotAt),
    ("placeAt", reads "placeAt" Place.Cart Subject.placeAt),
    ("stateAt", reads "stateAt" (.Borrowed ann) Subject.stateAt),
    ("conditionAt", reads "conditionAt" Condition.Worn Subject.conditionAt),
    ("remarkAt", reads "remarkAt" (some ⟨"note"⟩) Subject.remarkAt),
    ("tagsAt", reads "tagsAt" (.ofList [⟨"A-1"⟩]) Subject.tagsAt),
    ("marksAt", reads "marksAt" (.ofList [(ann, 2)]) Subject.marksAt),
    ("restAt", reads "restAt" ⟨3⟩ Subject.restAt),
    ("lostAt", reads "lostAt" true Subject.lostAt),
    ("visitsAt", reads "visitsAt" 4 Subject.visitsAt),
    ("codeAt", reads "codeAt" ⟨"B-2"⟩ Subject.codeAt),
    ("holderAt", reads "holderAt" bob Subject.holderAt) ]

private def ruleCases : List (String × List Case) :=
  [ ("isAvailable", copyStates.map fun s => rule "isAvailable" [toValue s] (Subject.isAvailable s)),
    ("holderOf", copyStates.map fun s => rule "holderOf" [toValue s] (Subject.holderOf s)),
    ("isWorn", sampleCopies.map fun c => rule "isWorn" [toValue c] (Subject.isWorn c)),
    ("available", sampleCopies.map fun c => rule "available" [toValue c] (Subject.available c)),
    ("describe", sampleCopies.map fun c => rule "describe" [toValue c] (Subject.describe c)),
    ("severity", sampleCopies.map fun c => rule "severity" [toValue c] (Subject.severity c)),
    ("lendable", sampleCopies.map fun c => rule "lendable" [toValue c] (Subject.lendable c)),
    ("dueDate", numbers.map fun n => rule "dueDate" [toValue n] (Subject.dueDate n)),
    ("waited", numbers.flatMap fun now => numbers.flatMap fun since => durations.map fun wait =>
      rule "waited" [toValue now, toValue since, toValue wait] (Subject.waited now since wait)),
    ("checkReader", readerIds.flatMap fun r => [[], [ann], [bob, ann]].flatMap fun known =>
      [(0 : Int), 2].map fun now =>
        rule "checkReader" [toValue r, toValue (Saniwa.Model.Set.ofList known), toValue now]
          (Subject.checkReader r (.ofList known) now)),
    ("overlapping", copySets.flatMap fun a => copySets.map fun b =>
      rule "overlapping" [toValue a, toValue b] (Subject.overlapping a b)),
    ("wellTagged", sampleCopies.map fun c => rule "wellTagged" [toValue c] (Subject.wellTagged c)),
    ("shadowing", copySets.flatMap fun a => copyIds.map fun id =>
      rule "shadowing" [toValue a, toValue id] (Subject.shadowing a id)),
    ("heldBy", copyStates.flatMap fun s => readerIds.map fun r =>
      rule "heldBy" [toValue s, toValue r] (Subject.heldBy s r)),
    ("table", copyIds.flatMap fun a => copyIds.map fun b =>
      rule "table" [toValue a, toValue b] (Subject.table a b)),
    ("tableKeys", copyIds.flatMap fun a => copyIds.map fun b =>
      rule "tableKeys" [toValue a, toValue b] (Subject.tableKeys a b)),
    ("quotaSum", [[], [(ann, (5 : Int))], [(clerk, 7), (bob, 2)]].flatMap fun codes =>
      readerIds.map fun r =>
        rule "quotaSum" [toValue (Saniwa.Model.Map.ofList codes), toValue r]
          (Subject.quotaSum (.ofList codes) r)),
    ("isStaff", readerIds.map fun r => rule "isStaff" [toValue r] (Subject.isStaff r)),
    ("inPair", readerIds.map fun r => rule "inPair" [toValue r] (Subject.inPair r)),
    ("visited", sampleCopies.map fun c => rule "visited" [toValue c] (Subject.visited c)),
    ("isChosen", conditions_.map fun c => rule "isChosen" [toValue c] (Subject.isChosen c)),
    ("freshDesk", numbers.map fun n => rule "freshDesk" [toValue n] (Subject.freshDesk n)) ]

private def boundedCases : List Case :=
  numbers.flatMap fun count => numbers.flatMap fun other =>
    let args := [toValue count, toValue other]
    let condition : Bool := decide ((count ≥ 0 ∧ count ≤ 9) ∧
      ((other > count ∨ ¬ other < count) ∨ other = 0))
    let required := valueCase s!"bounded requires {count} {other}" condition
      ((Eval.requires model "bounded" args).map .bool)
    if h : count ≥ 0 ∧ count ≤ 9 then
      if k : (other > count ∨ ¬ other < count) ∨ other = 0 then
        [required, rule "bounded" args (Subject.bounded count other h k)]
      else [required]
    else [required]

private def lendCases : List Case :=
  sampleCopies.flatMap fun copy => usages.flatMap fun used => [(0 : Int), 2].flatMap fun now =>
    [(ann, (0 : Int)), (bob, 2)].flatMap fun (r, at_) =>
      (Subject.checkReader r (.ofList [r]) at_).toList.flatMap fun checked =>
        let args := [toValue copy, toValue c1, toValue used, toValue now, toValue checked]
        let lent := lendWith copy c1 used now checked
        let required := valueCase s!"lend requires {used} {now}" lent.isSome
          ((Eval.requires model "lend" args).map .bool)
        required :: (lent.map fun outcome => rule "lend" args outcome).toList

private def compareRules : IO Unit := do
  for (name, cases) in ruleCases ++ readCases do agree name cases
  agree "bounded" boundedCases
  agree "lend" lendCases

#eval compareRules
#eval compareOperations transitions
#eval compareOperations actions
#eval compareInvariants

private def comparedRules : List String :=
  (ruleCases ++ readCases).map (·.1) ++ ["bounded", "lend"]

private def declared (section_ : String) (key : String := "name") : List String :=
  ((model.getObjValAs? (Array Json) section_).toOption.getD #[]).toList.filterMap fun j =>
    (j.getObjValAs? String key).toOption

private def same (a b : List String) : Bool :=
  a.toArray.qsort (· < ·) == b.toArray.qsort (· < ·)

#guard same comparedRules (declared "functions")
#guard same (transitions.map (·.1)) (declared "transitions")
#guard same (actions.map (·.1)) (declared "actions")
#guard same (invariants.map (·.1)) (declared "invariants")

private def fixedValues : List (String × Case) :=
  let constant {α : Type} [ToValue α] (name : String) (value : α) : String × Case :=
    (name, valueCase name value (do
      Eval.eval model {} (← (← Eval.find model "constants" name).getObjVal? "value")))
  let choice {α : Type} [ToValue α] (name : String) (value : α) : String × Case :=
    (name, valueCase name value (do
      Eval.eval model {} (← (← Eval.find model "choices" name).getObjVal? "value")))
  [ constant "loanPeriod" Saniwa.Model.loanPeriod, constant "loanLimit" Saniwa.Model.loanLimit,
    constant "staff" Saniwa.Model.staff, constant "homePage" Saniwa.Model.homePage,
    constant "spare" Saniwa.Model.spare, constant "quotas" Saniwa.Model.quotas,
    constant "firstDue" Saniwa.Model.firstDue, choice "shelves" Saniwa.Model.shelves,
    choice "conditions" Saniwa.Model.conditions, choice "newcomers" Saniwa.Model.newcomers,
    choice "usages" Saniwa.Model.usages ]

#eval agree "fixed values" (fixedValues.map (·.2))
#guard same (fixedValues.map (·.1)) (declared "constants" ++ declared "choices")

private def missingValues : List (String × Case) :=
  let of {α : Type} [ToValue α] [Inhabited α] (name : String) : String × Case :=
    (name, valueCase s!"missing {name}" (default : α) (do
      let ty := Json.mkObj [("kind", "named"), ("name", name)]
      Eval.missing model ty))
  [ of (α := ReaderId) "ReaderId", of (α := CopyId) "CopyId", of (α := TicketId) "TicketId",
    of (α := ShelfCode) "ShelfCode", of (α := HomePage) "HomePage", of (α := Remark) "Remark",
    of (α := Condition) "Condition", of (α := LoanError) "LoanError",
    of (α := CopyState) "CopyState", of (α := Place) "Place", of (α := Slot) "Slot",
    of (α := Desk) "Desk", of (α := Copy) "Copy", of (α := Duration) "Duration" ]

#eval agree "missing values" (missingValues.map (·.2))
#guard same (missingValues.map (·.1)) (declared "types")

#eval agree "initial state"
  [{ label := "initial",
     expected := shown (storeOf World.initial
      { CopyLent := .ofList [], LendRefused := .ofList [] }),
     actual := (Eval.initial model).map shown }]

private partial def rewrite (f : Json → Json) (j : Json) : Json :=
  match f j with
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, rewrite f v))
  | .arr items => .arr (items.map (rewrite f))
  | other => other

private def has (j : Json) (key value : String) : Bool :=
  (j.getObjValAs? String key).toOption == some value

private def inEntry (section_ key name : String) (f : Json → Json) : Json :=
  let items := (model.getObjValAs? (Array Json) section_).toOption.getD #[]
  model.setObjVal! section_ <| .arr <| items.map fun entry =>
    if has entry key name then rewrite f entry else entry

private def totalRead : Json := inEntry "transitions" "name" "returnCopy" fun j =>
  if has j "kind" "letKey" && has j "name" "holder" then
    .mkObj [("kind", "let"), ("name", "holder"), ("value", .mkObj
      [("kind", "mapGet"), ("map", j.getObjValD "map"), ("key", j.getObjValD "key")])]
  else j

private def withoutAdditions : Json := inEntry "actions" "name" "bringBack" fun j =>
  match j.getObjVal? "additional" with
  | .ok _ => .mkObj [("kind", "run"), ("transition", j.getObjValD "transition"),
      ("args", j.getObjValD "args")]
  | .error _ => j

private def partialApplication : Json := inEntry "applications" "event" "CopyLent" fun
  | .arr items => .arr (items.filter fun s => !has s "variable" "due")
  | j => j

private def otherMissing : Json := inEntry "types" "name" "Condition" fun j =>
  if has j "kind" "variant" then j.setObjVal! "name" "Worn" else j

#guard copyIds.any fun id => states.any fun (w, log) =>
  let start := storeOf w log
  (Eval.transition totalRead "returnCopy" start [toValue id]).toOption.map (·.map shown) !=
    (Eval.transition model "returnCopy" start [toValue id]).toOption.map (·.map shown)

#guard copyIds.any fun id => states.any fun (w, log) =>
  let start := storeOf w log
  (Eval.action withoutAdditions "bringBack" start [toValue id]).toOption.map (·.map shown) !=
    (Eval.action model "bringBack" start [toValue id]).toOption.map (·.map shown)

#guard copyIds.any fun id => states.any fun (w, log) =>
  let start := storeOf w log
  let args := [toValue id, toValue ann, toValue (0 : Int)]
  (Eval.transition partialApplication "checkOut" start args).toOption.map (·.map shown) !=
    (Eval.transition model "checkOut" start args).toOption.map (·.map shown)

#guard (Eval.call otherMissing "conditionAt" [.mkMap .null [], toValue c1]).toOption !=
  (call "conditionAt" [.mkMap .null [], toValue c1]).toOption

end Tests.Model
