import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

transition loseLentCopy (bookId : BookId)
  match books[bookId].state
    OnShelf => disabled
    Lent loan => lost += bookId

transition returnLentCopy (bookId : BookId)
  match books[bookId].state
    OnShelf => disabled
    Lent loan =>
      require loan in loans
      books[bookId] := books[bookId] with state : OnShelf

action hideLentCopy
  "Loses a lent copy"
  pick bookId in keys(books)
  run loseLentCopy(bookId)

action returnCopy
  "Returns a lent copy"
  pick bookId in keys(books)
  run returnLentCopy(bookId)

action extendLoan
  "Moves the due date of the loan that holds the copy"
  pick bookId in keys(books)
  match books[bookId].state
    OnShelf => disabled
    Lent loan =>
      require loan in loans
      loans[loan] := loans[loan] with dueAt : clock

open Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

private def lent : World :=
  { (default : World) with
    books := .ofList [(b1, { state := .Lent l1, reservedFor := none })] }

private def recorded : World :=
  { lent with clock := 5, loans := .ofList [(l1, { book := b1, member := m1, dueAt := 0 })] }

#guard (loseLentCopy b1 lent).map (·.lost.contains b1) == some true
#guard (loseLentCopy b1 default).isNone
#guard (returnLentCopy b1 recorded).map (fun w => (w.books.get! b1).state) == some .OnShelf
#guard (returnLentCopy b1 lent).isNone
#guard (extendLoan b1 recorded).map (fun w => (w.loans.get! l1).dueAt) == some 5
#guard (extendLoan b1 lent).isNone

#eval expectAgreement program "hideLentCopy" hideLentCopy
#eval expectAgreement program "returnCopy" returnCopy
#eval expectAgreement program "extendLoan" extendLoan

#guard exercised program "hideLentCopy" hideLentCopy
#guard exercised program "returnCopy" returnCopy
#guard exercised program "extendLoan" extendLoan

#guard_msgs in
#check_action_scopes
