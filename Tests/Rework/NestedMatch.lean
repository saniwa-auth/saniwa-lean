import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

rule heldLoan (book : Book) : Option LoanId
  "Returns the loan that holds the copy"
  match book.state
    OnShelf => None
    Lent(loan) => Some(loan)

rule takeable (book : Book) : Book or LendError
  "Returns the copy if it is on the shelf"
  require book.state = OnShelf
    else NotAvailable [nested/shelf]
  ok (book)

transition sortCopy (bookId : BookId) (member : MemberId)
  match books[bookId].reservedFor
    Some holder =>
      match heldLoan(books[bookId])
        Some loan => lost += bookId
        None => members += holder
    None => refusals += member

transition weighCopy (bookId : BookId) (member : MemberId)
  match books[bookId].reservedFor
    Some holder =>
      match takeable(books[bookId])
        ok free => lost += bookId
        NotAvailable, LimitReached, Reserved => disabled
    None => refusals += member

action sortOne
  "Runs the nested branches of a transition"
  pick bookId in keys(books)
  pick member in members
  run sortCopy(bookId, member)

action weighOne
  "Runs a branch that follows a match on a result"
  pick bookId in keys(books)
  pick member in members
  run weighCopy(bookId, member)

action sortDirectly
  "Nests the branches in the action"
  pick bookId in keys(books)
  pick member in members
  match books[bookId].reservedFor
    Some holder =>
      match heldLoan(books[bookId])
        Some loan => lost += bookId
        None => members += holder
    None => refusals += member

basis nested/shelf
  "Only a copy on the shelf can be taken"
  applies library/loan/shelf

open Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

private def world : World :=
  { (default : World) with
    books := .ofList [(b1, { state := .OnShelf, reservedFor := none }),
      (b2, { state := .OnShelf, reservedFor := some m1 })]
    members := .ofList [m2] }

#guard (sortOne b1 m2 world).map (·.refusals.contains m2) == some true
#guard (sortOne b2 m2 world).map (·.members.contains m1) == some true
#guard (weighOne b1 m2 world).map (·.refusals.contains m2) == some true
#guard (weighOne b2 m2 world).map (·.lost.contains b2) == some true
#guard (sortDirectly b1 m2 world).map (·.refusals.contains m2) == some true
#guard (sortDirectly b2 m2 world).map (·.members.contains m1) == some true

#eval expectAgreement program "sortOne" sortOne
#eval expectAgreement program "weighOne" weighOne
#eval expectAgreement program "sortDirectly" sortDirectly

#guard_msgs in
#check_action_scopes
