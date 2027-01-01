import Tests.Declarations.Model.Lending
import Tests.Declarations.Model.Eval

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

class ToValue (α : Type) where
  toValue : α → Eval.Value

export ToValue (toValue)

unsafe def elementsImpl {α : Type} (s : Saniwa.Model.Set α) : List α := unsafeCast s

@[implemented_by elementsImpl]
opaque elements {α : Type} (s : Saniwa.Model.Set α) : List α

unsafe def entriesImpl {κ ν : Type} (m : Saniwa.Model.Map κ ν) : List (κ × ν) :=
  unsafeCast m

@[implemented_by entriesImpl]
opaque entries {κ ν : Type} (m : Saniwa.Model.Map κ ν) : List (κ × ν)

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

instance : ToValue LabelError := ⟨fun
  | .Unreadable => .variant "LabelError" "Unreadable" none
  | .Foreign code => .variant "LabelError" "Foreign" (some (toValue code))⟩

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

def storeOf (w : World) (log : Subject.History) : Eval.Store :=
  let ⟨copies, readers, tickets, clock, due, loans, refusals, flagged, latest, desk, home⟩ := w
  let ⟨lent, refused⟩ := log
  { state :=
      [("copies", toValue copies), ("readers", toValue readers), ("tickets", toValue tickets),
        ("clock", toValue clock), ("due", toValue due), ("loans", toValue loans),
        ("refusals", toValue refusals), ("flagged", toValue flagged), ("latest", toValue latest),
        ("desk", toValue desk), ("home", toValue home)]
    history := [("CopyLent", toValue lent), ("LendRefused", toValue refused)] }

def shown (store : Eval.Store) : String :=
  let bindings (items : List (String × Eval.Value)) : String :=
    ", ".intercalate <| (items.toArray.qsort fun a b => a.1 < b.1).toList.map
      fun (n, v) => s!"{n}={v.key}"
  s!"state [{bindings store.state}] history [{bindings store.history}]"

structure Case where
  label : String
  expected : String
  actual : Except String String
  happens : Bool := true

def valueCase {α : Type} [ToValue α] (label : String) (expected : α)
    (actual : Except String Eval.Value) : Case :=
  { label, expected := (toValue expected).key, actual := actual.map Eval.Value.key }

def stepCase (label : String) (expected : Option (World × Subject.History))
    (actual : Except String (Option Eval.Store)) : Case :=
  let none_ := "does not happen"
  { label, happens := expected.isSome,
    expected := (expected.map fun (w, log) => shown (storeOf w log)).getD none_,
    actual := actual.map fun found => (found.map shown).getD none_ }

def differing (cases : List Case) : List Case :=
  cases.filter fun c => c.actual.toOption != some c.expected

def agree (name : String) (cases : List Case) : IO Unit := do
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

def exercise (name : String) (cases : List Case) : IO Unit := do
  agree name cases
  unless cases.any (·.happens) && cases.any (!·.happens) do
    throw <| IO.userError s!"{name}: the cases do not include both outcomes"

def c1 : CopyId := ⟨"c1"⟩
def c2 : CopyId := ⟨"c2"⟩
def c9 : CopyId := ⟨"c9"⟩
def ann : ReaderId := ⟨"ann"⟩
def bob : ReaderId := ⟨"bob"⟩
def carol : ReaderId := ⟨"carol"⟩
def clerk : ReaderId := ⟨"staff"⟩
def t1 : TicketId := ⟨"t1"⟩
def t9 : TicketId := ⟨"t9"⟩

def copyIds : List CopyId := [c1, c2, c9]
def readerIds : List ReaderId := [ann, bob, clerk, carol, ⟨""⟩]
def conditions_ : List Condition := [.Good, .Worn]

def plain : Copy :=
  { state := .Available, condition := .Good, place := .Cart, visits := 0, lost := false,
    remark := none, rest := ⟨0⟩, tags := .ofList [], marks := .ofList [] }

def lentTo (reader : ReaderId) : Copy :=
  { plain with
    state := .Borrowed reader, condition := .Worn, place := .Shelved ⟨"A-1"⟩, visits := 2,
    remark := some ⟨"note"⟩, rest := ⟨4⟩, tags := .ofList [⟨"A-1"⟩],
    marks := .ofList [(ann, 5)] }

def sampleCopies : List Copy :=
  [plain, lentTo bob, lentTo ann, { plain with condition := .Worn }, { plain with lost := true },
    { lentTo ann with lost := true, condition := .Good },
    { plain with tags := .ofList [⟨"Z-9"⟩, ⟨"B-2"⟩], visits := 7 }]

def labelImpl (id : CopyId) : ShelfCode :=
  ⟨if id.value == "c1" then "A-1" else if id.value == "c2" then "B-2" else "Z-9"⟩

def scanImpl (code : ShelfCode) : Except LabelError CopyId :=
  if code.value == "A-1" then .ok ⟨"c1"⟩
  else if code.value == "C-3" then .ok ⟨"c2"⟩
  else if code.value == "B-2" then .error (.Foreign ⟨"C-3"⟩)
  else .error .Unreadable

def precedesImpl (first second : CopyId) : Bool := decide (first.value < second.value)

instance labelPrinter : Saniwa.Model.labelOf.External := ⟨labelImpl⟩

instance labelScanner : Saniwa.Model.scanLabel.External := ⟨scanImpl⟩

instance shelfOrder : Saniwa.Model.precedes.External := ⟨precedesImpl⟩

def externals : Eval.Externals
  | "labelOf", [.text id] => some (toValue (labelImpl ⟨id⟩))
  | "scanLabel", [.text code] => some (toValue (scanImpl ⟨code⟩))
  | "precedes", [.text first, .text second] => some (toValue (precedesImpl ⟨first⟩ ⟨second⟩))
  | _, _ => none

def model : Eval.Program := { json := (Json.parse lending).toOption.getD .null, externals }

def codes : List ShelfCode := [⟨"A-1"⟩, ⟨"B-2"⟩, ⟨"C-3"⟩, ⟨"Z-9"⟩, ⟨""⟩]

def copyStates : List CopyState := [.Available, .Borrowed ann, .Borrowed bob]

def shelf (copies : List (CopyId × Copy)) (readers : List ReaderId)
    (loans : List (CopyId × ReaderId) := []) : World :=
  { World.initial with
    copies := .ofList copies, readers := .ofList readers, loans := .ofList loans,
    tickets := .ofList [t1] }

def worlds : List World :=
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

def lendWith (copy : Copy) (id : CopyId) (used now : Int) (checked : Subject.ReaderChecked) :
    Option (Outcome LoanError Subject.CopyLent Subject.LendRefused) :=
  if h : used ≥ 0 ∧ used ≤ 9 then
    if k : checked.«at» = now then some (Subject.lend copy id used now checked h k) else none
  else none

def lentEvents : List Subject.CopyLent :=
  (Subject.checkReader ann (.ofList [ann]) 0).toList.filterMap fun checked =>
    match lendWith plain c1 0 0 checked with
    | some (.ok event) => some event
    | _ => none

def refusedEvents : List Subject.LendRefused :=
  (Subject.checkReader bob (.ofList [bob]) 0).toList.filterMap fun checked =>
    match lendWith plain c1 1 0 checked with
    | some (.recorded _ event) => some event
    | _ => none

#guard lentEvents.length == 1 && refusedEvents.length == 1

def histories : List Subject.History :=
  [ { CopyLent := .ofList [], LendRefused := .ofList [] },
    { CopyLent := .ofList lentEvents, LendRefused := .ofList refusedEvents } ]

def starts : List (World × Subject.History) :=
  worlds.flatMap fun w => histories.map fun log => (w, log)

def kept (log : Subject.History) (step : Option World) :
    Option (World × Subject.History) :=
  step.map (·, log)

def usages : List Int := [-1, 0, 1, 2, 9, 10]

def hookless {α : Type} : α → World → World → Option World := fun _ _ post => some post

structure Op where
  name : String
  args : String
  lean : World → Subject.History → Option (World × Subject.History)
  ir : Eval.Store → Except String (Option Eval.Store)

def transitionOp (name : String) (args : List Eval.Value)
    (lean : World → Subject.History → Option (World × Subject.History)) : Op :=
  { name, args := " ".intercalate (args.map Eval.Value.key), lean,
    ir := fun store => Eval.transition model name store args }

def actionOp (name : String) (picks : List Eval.Value)
    (lean : World → Subject.History → Option (World × Subject.History)) : Op :=
  { name, args := " ".intercalate (picks.map Eval.Value.key), lean,
    ir := fun store => Eval.action model name store picks }

def transitions : List (String × List Op) :=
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
    ("flagScanned", codes.map fun code =>
      transitionOp "flagScanned" [toValue code] fun w log => kept log (Subject.flagScanned code w)),
    ("flagForeign", copyIds.map fun id => transitionOp "flagForeign" [toValue id] fun w log =>
      kept log (Subject.flagForeign id w)),
    ("tidy", [transitionOp "tidy" [] fun w log => kept log (Subject.tidy w)]),
    ("checkOut", copyIds.flatMap fun id => readerIds.flatMap fun r => usages.map fun used =>
      transitionOp "checkOut" [toValue id, toValue r, toValue used] fun w log =>
        Subject.checkOut id r used w log) ]

def actions : List (String × List Op) :=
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
      kept log (Subject.shelve id w)),
    ("scan", codes.map fun code => actionOp "scan" [toValue code] fun w log =>
      kept log (Subject.scan code w)),
    ("relabel", copyIds.map fun id => actionOp "relabel" [toValue id] fun w log =>
      kept log (Subject.relabel id w)) ]

def states : List (World × Subject.History) :=
  let reached := starts.flatMap fun (w, log) =>
    actions.flatMap fun (_, ops) => ops.filterMap fun op => op.lean w log
  let all := starts ++ reached
  let unique := all.foldl (init := (({} : Std.HashSet String), #[])) fun (seen, found) (w, log) =>
    let key := shown (storeOf w log)
    if seen.contains key then (seen, found) else (seen.insert key, found.push (w, log))
  unique.2.toList

def operationCases (ops : List Op) : List Case :=
  states.flatMap fun (w, log) => ops.map fun op =>
    stepCase s!"{op.name} {op.args} from {shown (storeOf w log)}" (op.lean w log)
      (op.ir (storeOf w log))

def compareOperations (all : List (String × List Op)) : IO Unit :=
  all.forM fun (name, ops) =>
    if name == "enrol" then agree name (operationCases ops)
    else exercise name (operationCases ops)

def invariants :
    List (String × (World → Subject.History → Bool)) :=
  [ ("loansAreBorrowed", fun w _ => Subject.loansAreBorrowed w),
    ("lentReadersKnown", Subject.lentReadersKnown),
    ("refusedAreNoted", Subject.refusedAreNoted),
    ("flaggedAreReadable", fun w _ => Subject.flaggedAreReadable w) ]


def declared (section_ : String) (key : String := "name") : List String :=
  ((model.json.getObjValAs? (Array Json) section_).toOption.getD #[]).toList.filterMap fun j =>
    (j.getObjValAs? String key).toOption

def same (a b : List String) : Bool :=
  a.toArray.qsort (· < ·) == b.toArray.qsort (· < ·)

def call (name : String) (args : List Eval.Value) : Except String Eval.Value :=
  Eval.call model name args

def rule {α : Type} [ToValue α] (name : String) (args : List Eval.Value) (expected : α) :
    Case :=
  valueCase s!"{name} {" ".intercalate (args.map Eval.Value.key)}" expected (call name args)

end Tests.Model
