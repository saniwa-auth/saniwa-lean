import Tests.Semantics.Eval
import Tests.Semantics.ExpressionVocabulary

namespace Tests.Semantics

open Saniwa.Model

class ToValue (α : Type) where
  toValue : α → Value

export ToValue (toValue)

instance : ToValue Bool := ⟨.bool⟩
instance : ToValue Int := ⟨.int⟩
instance : ToValue MemberId := ⟨(.str ·.value)⟩
instance : ToValue BookId := ⟨(.str ·.value)⟩
instance : ToValue LoanId := ⟨(.str ·.value)⟩
instance : ToValue Ticket := ⟨(.str ·.value)⟩
instance : ToValue Duration := ⟨fun d => .mkRecord "Duration" [("seconds", .int d.seconds)]⟩

instance {α : Type} [ToValue α] : ToValue (Option α) := ⟨fun o => .option (o.map toValue)⟩

instance {ε α : Type} [ToValue ε] [ToValue α] : ToValue (Except ε α) := ⟨fun
  | .ok v => .result true (toValue v)
  | .error e => .result false (toValue e)⟩

instance : ToValue BookState := ⟨fun
  | .OnShelf => .variant "BookState" "OnShelf" none
  | .Lent loan => .variant "BookState" "Lent" (some (toValue loan))⟩

instance : ToValue LendError := ⟨fun
  | .NotAvailable => .variant "LendError" "NotAvailable" none
  | .LimitReached => .variant "LendError" "LimitReached" none
  | .Reserved => .variant "LendError" "Reserved" none⟩

instance : ToValue ShelfMark := ⟨fun ⟨shelf⟩ => .mkRecord "ShelfMark" [("shelf", toValue shelf)]⟩

instance : ToValue MarkError := ⟨fun
  | .Unreadable => .variant "MarkError" "Unreadable" none
  | .Foreign mark => .variant "MarkError" "Foreign" (some (toValue mark))⟩

instance : ToValue Book := ⟨fun ⟨state, reservedFor⟩ =>
  .mkRecord "Book" [("state", toValue state), ("reservedFor", toValue reservedFor)]⟩

instance : ToValue Loan := ⟨fun ⟨book, member, dueAt⟩ =>
  .mkRecord "Loan" [("book", toValue book), ("member", toValue member), ("dueAt", toValue dueAt)]⟩

instance : ToValue Desk := ⟨fun ⟨isOpen⟩ => .mkRecord "Desk" [("isOpen", toValue isOpen)]⟩

def externs : Externs
  | "inGoodStanding", [.str m] => some (toValue (inGoodStanding ⟨m⟩))
  | "withinLimit", [.str m] => some (toValue (withinLimit ⟨m⟩))
  | "loanIdOf", [.str t] => some (toValue (loanIdOf ⟨t⟩))
  | "loanPeriod", [] => some (toValue loanPeriod)
  | "parseMark", [.str t] => some (toValue (parseMark ⟨t⟩))
  | "scanShelf", [.str t] => some (toValue (scanShelf ⟨t⟩))
  | _, _ => none

structure Fixture where
  books : List (BookId × Book) := []
  loans : List (LoanId × Loan) := []
  clock : Int := 0
  members : List MemberId := []
  tickets : List Ticket := []
  refusals : List MemberId := []
  lost : List BookId := []
  isOpen : Bool := false

namespace Fixture

def world (f : Fixture) : World :=
  { books := .ofList f.books, loans := .ofList f.loans, clock := f.clock,
    members := .ofList f.members, tickets := .ofList f.tickets, refusals := .ofList f.refusals,
    lost := .ofList f.lost, desk := { isOpen := f.isOpen } }

private def table {α β : Type} [ToValue α] [ToValue β] [Inhabited β] (entries : List (α × β)) :
    Value :=
  .mkMap (entries.map fun (k, v) => (toValue k, toValue v)) (toValue (default : β))

private def items {α : Type} [ToValue α] (xs : List α) : Value := .mkSet (xs.map toValue)

def value (f : Fixture) : Value :=
  .mkRecord "World"
    [("books", table f.books), ("loans", table f.loans), ("clock", toValue f.clock),
      ("members", items f.members), ("tickets", items f.tickets),
      ("refusals", items f.refusals), ("lost", items f.lost),
      ("desk", toValue ({ isOpen := f.isOpen } : Desk))]

end Fixture

def b1 : BookId := ⟨"b1"⟩
def b2 : BookId := ⟨"b2"⟩
def absentBook : BookId := ⟨"b9"⟩
def l1 : LoanId := ⟨"l1"⟩
def l2 : LoanId := ⟨"l2"⟩
def defaultLoan : LoanId := default
def m1 : MemberId := ⟨"m1"⟩
def m2 : MemberId := ⟨"m2"⟩
def outsider : MemberId := ⟨"m9"⟩
def t1 : Ticket := ⟨"t1"⟩
def absentTicket : Ticket := ⟨"t9"⟩
def foreignTicket : Ticket := ⟨"t2"⟩

private def shelved : Book := { state := .OnShelf, reservedFor := none }
private def held : Book := { state := .OnShelf, reservedFor := some m1 }
private def lentOut : Book := { state := .Lent l1, reservedFor := none }
private def lentHeld : Book := { state := .Lent l1, reservedFor := some m2 }
private def loanOfB1 : Loan := { book := b1, member := m1, dueAt := 7 }

def fixtures : List Fixture :=
  [ {},
    { books := [(b1, shelved), (b2, held)], members := [m1, m2], tickets := [t1], isOpen := true },
    { books := [(b1, lentOut), (b2, shelved)], loans := [(l1, loanOfB1)], members := [m1],
      tickets := [t1], clock := 3 },
    { books := [(b1, lentHeld)], loans := [(l1, loanOfB1), (defaultLoan, loanOfB1)],
      members := [m1, m2], tickets := [t1], refusals := [m1], lost := [b2], clock := 9,
      isOpen := true },
    { books := [(b1, held), (b2, { state := .Lent l2, reservedFor := some m1 })],
      loans := [(l2, { book := b2, member := m2, dueAt := 0 })], members := [m2],
      tickets := [t1], refusals := [m2], lost := [absentBook, b2], clock := 1 },
    { books := [(b2, lentOut)], loans := [(l2, loanOfB1)], members := [m1], tickets := [t1],
      refusals := [outsider], lost := [absentBook, b2] },
    { books := [(b1, shelved), (b2, lentOut)], loans := [(l1, loanOfB1)], members := [m1, m2],
      tickets := [t1, absentTicket, foreignTicket], refusals := [m1], clock := 9 } ]

class Domain (α : Type) where
  values : List (α × Value)

@[instance_reducible] def domainOf {α : Type} [ToValue α] (xs : List α) : Domain α :=
  ⟨xs.map fun x => (x, toValue x)⟩

instance : Domain Bool := domainOf [false, true]
instance : Domain Int := domainOf [0, 3, 9]
instance : Domain BookId := domainOf [b1, b2, absentBook]
instance : Domain LoanId := domainOf [l1, l2, defaultLoan]
instance : Domain MemberId := domainOf [m1, m2, outsider]
instance : Domain Ticket := domainOf [t1, absentTicket]
instance : Domain BookState := domainOf [.OnShelf, .Lent l1, .Lent l2]
instance : Domain (Option MemberId) := domainOf [none, some m1, some m2]
instance : Domain Book := domainOf
  [shelved, held, lentOut, lentHeld, { state := .Lent l2, reservedFor := some m1 }]
instance : Domain Loan := domainOf [loanOfB1, { book := b2, member := m2, dueAt := 0 }]

instance : Domain (Set BookId) :=
  ⟨[[], [b1], [b2, absentBook]].map fun xs => (.ofList xs, .mkSet (xs.map toValue))⟩

private def asBool : Value → Option Bool
  | .bool b => some b
  | _ => none

private def asInt : Value → Option Int
  | .int i => some i
  | _ => none

private def asStr : Value → Option String
  | .str s => some s
  | _ => none

private def asBookState : Value → Option BookState
  | .variant "BookState" "OnShelf" none => some .OnShelf
  | .variant "BookState" "Lent" (some (.str loan)) => some (.Lent ⟨loan⟩)
  | _ => none

private def asMember : Value → Option MemberId := fun v => (⟨·⟩) <$> asStr v

private def asBook : Value → Option Book
  | .record "Book" [("reservedFor", .option reserved), ("state", state)] => do
    return { state := ← asBookState state, reservedFor := ← reserved.mapM asMember }
  | _ => none

private def asLoan : Value → Option Loan
  | .record "Loan" [("book", .str book), ("dueAt", .int dueAt), ("member", .str member)] =>
    some { book := ⟨book⟩, member := ⟨member⟩, dueAt }
  | _ => none

private def asSet {α : Type} (item : String → α) : Value → Option (Set α)
  | .set xs => return .ofList (← xs.mapM fun x => item <$> asStr x)
  | _ => none

private def asMap {κ ν : Type} (key : String → κ) (entry : Value → Option ν) :
    Value → Option (Map κ ν)
  | .map entries _ => return .ofList (← entries.mapM fun (k, v) => do
      return (key (← asStr k), ← entry v))
  | _ => none

def sameWorld (world : World) (v : Value) : Bool :=
  let ⟨books, loans, clock, members, tickets, refusals, lost, desk⟩ := world
  match v with
  | .record "World" fields =>
    let read {α : Type} (name : String) (decode : Value → Option α) : Option α :=
      fields.lookup name >>= decode
    let isOpen : Value → Option Bool
      | .record "Desk" [("isOpen", b)] => asBool b
      | _ => none
    fields.length == 8 &&
      read "books" (asMap (⟨·⟩) asBook) == some books &&
      read "loans" (asMap (⟨·⟩) asLoan) == some loans &&
      read "clock" asInt == some clock &&
      read "members" (asSet (⟨·⟩)) == some members &&
      read "tickets" (asSet (⟨·⟩)) == some tickets &&
      read "refusals" (asSet (⟨·⟩)) == some refusals &&
      read "lost" (asSet (⟨·⟩)) == some lost &&
      read "desk" isOpen == some desk.isOpen
  | _ => false

end Tests.Semantics
