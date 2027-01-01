import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

transition giveBackCopy (loanId : LoanId)
  let loan = loans[loanId]
  require books[loan.book].state = Lent(loanId)
  books[loan.book] := books[loan.book] with state : OnShelf

action bringBack
  "Names the picked value like a let statement of the transition"
  pick loan in keys(loans)
  run giveBackCopy(loan)

action bringBackUnreserved
  "Runs the same transition inside a branch"
  pick loan in keys(loans)
  match books[loans[loan].book].reservedFor
    Some holder => disabled
    None => run giveBackCopy(loan)

transition releaseCopy (bookId : BookId) (member : MemberId)
  match books[bookId].reservedFor
    Some holder =>
      require holder = member
      books[bookId] := books[bookId] with reservedFor : None
    None => disabled

action release
  "Names the picked value like a binder of the transition"
  pick bookId in keys(books)
  pick holder in members
  run releaseCopy(bookId, holder)

transition extendClock (loanId : LoanId) (limit : Int)
  let loanPeriod = loans[loanId]
  require loanPeriod.dueAt < limit
  clock := limit

action extend
  "Passes an external constant that the transition uses as a local name"
  pick loanId in keys(loans)
  run extendClock(loanId, clock + loanPeriod)

open Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

private def world : World :=
  { (default : World) with
    books := .ofList [(b1, { state := .Lent l1, reservedFor := none }),
      (b2, { state := .OnShelf, reservedFor := some m1 })]
    loans := .ofList [(l1, { book := b1, member := m1, dueAt := 0 })]
    members := .ofList [m1, m2]
    clock := 5 }

#guard (bringBack l1 world).map (fun w => (w.books.get! b1).state) == some .OnShelf
#guard (bringBack l2 world).isNone
#guard (bringBackUnreserved l1 world).map (fun w => (w.books.get! b1).state) == some .OnShelf
#guard (release b2 m1 world).map (fun w => (w.books.get! b2).reservedFor) == some none
#guard (release b2 m2 world).isNone
#guard (extend l1 world).map (·.clock) == some 5

#eval expectAgreement program "bringBack" bringBack
#eval expectAgreement program "bringBackUnreserved" bringBackUnreserved
#eval expectAgreement program "release" release
#eval expectAgreement program "extend" extend

#guard exercised program "bringBack" bringBack
#guard exercised program "bringBackUnreserved" bringBackUnreserved
#guard exercised program "release" release
#guard exercised program "extend" extend

#guard_msgs in
#check_action_scopes
