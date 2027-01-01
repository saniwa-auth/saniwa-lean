import Saniwa.Syntax
import Tests.Library

event StandingChecked { member : MemberId, at : Int } from checkStanding

event BookLent { book : BookId, member : MemberId, loan : LoanId, at : Int } from lend

event LendRefused { book : BookId, member : MemberId } from lend

rule checkStanding (member : MemberId) (now : Int) : Option StandingChecked
  "Confirms that the member is in good standing"
  if inGoodStanding(member) [loan/standing]
    then Some(StandingChecked { member : member, at : now })
    else None

rule isOnShelf (book : Book) : Bool [loan/shelf]
  "Reports whether the book is on the shelf"
  match book.state
    OnShelf => true
    Lent(_) => false

rule available (book : Book) : Book or LendError
  "Returns the book if it can be lent"
  match book.state
    OnShelf => ok (book) [loan/shelf]
    Lent(_) => error NotAvailable

rule dueDate (now : Int) : Int
  "Computes the due date of a loan made now"
  now + loanPeriod [loan/due]

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

rule lendIfFree (book : Book) (loan : LoanId) : Book
  "Lends the book only if it is on the shelf"
  match book.state
    OnShelf => markLent(book, loan)
    Lent(_) => book

rule reservedByOther (book : Book) (member : MemberId) : Bool
  "Reports whether another member has reserved the book"
  match book.reservedFor
    Some(holder) => not holder = member [loan/reservation]
    None         => false

rule lend (book : Book where book.state = OnShelf) (bookId : BookId) (loanId : LoanId) (now : Int)
    (checked : StandingChecked where checked.at = now)
    : BookLent or LendError records LendRefused
  "Lends a book to a member whose standing has been confirmed"
  require withinLimit(checked.member)
    else LimitReached   [loan/limit]
  require not reservedByOther(book, checked.member)
    else Reserved record LendRefused { book : bookId, member : checked.member }
  ok BookLent { book : bookId, member : checked.member, loan : loanId, at : now }

rule anyFailure (flag : Bool) : Bool
  "Calls a rule that is named like an outcome and is defined later"
  failed(flag) and recorded(flag)

rule failed (flag : Bool) : Bool
  "Inverts the flag"
  not flag

rule recorded (flag : Bool) : Bool
  "Inverts the flag twice"
  not failed(flag)

history BookLent, LendRefused

group people = members, refusals
group stock = tickets, lost

on BookLent (lent)
  books[lent.book] := books[lent.book] with state : Lent(lent.loan)
  loans[lent.loan] := Loan { book : lent.book, member : lent.member, dueAt : dueDate(lent.at) }
  unchanged clock, people, stock, desk

on LendRefused (refused)
  refusals += refused.member
  unchanged books, loans, clock, members, stock, desk

transition lendByEvents (bookId : BookId) (member : MemberId) (ticket : Ticket)
  let loanId = loanIdOf(ticket)
  let book = books[bookId]
  match checkStanding(member, clock)
    None => disabled
    Some checked =>
      require book.state = OnShelf
      match lend(book, bookId, loanId, clock, checked)
        ok lent =>
          require loanId not in loans
          apply lent
        NotAvailable, LimitReached => disabled
        Reserved refused =>
          apply refused

transition checkOut (bookId : BookId) (member : MemberId) (ticket : Ticket)
  let loanId = loanIdOf(ticket)
  let book = books[bookId]
  refusals += member
    when not withinLimit(member)
  match available(book)
    ok free =>
      require loanId not in loans
      books[bookId] := free with state : Lent(loanId)
      loans[loanId] := Loan { book : bookId, member : member, dueAt : dueDate(clock) }
      also(bookId)
    NotAvailable, LimitReached, Reserved => disabled

transition giveBack (loanId : LoanId)
  let loan = loans[loanId]
  require books[loan.book].state = Lent(loanId)
  books[loan.book] := books[loan.book] with state : OnShelf

action borrow
  "A member borrows a book"
  pick bookId in keys(books)
  pick member in members
  generate ticket in tickets
  run checkOut(bookId, member, ticket)
  no response "The loan desk answers in person"

attacker action hoard
  "An attacker borrows a book and hides it"
  pick bookId in keys(books)
  pick member in members
  generate ticket in tickets
  run checkOut(bookId, member, ticket) also (hidden) {
    lost += hidden }

invariant oneBookPerLoan [loan/invariant/one-loan]
  for all first in keys(loans), second in keys(loans):
    first = second implies loans[first].book = loans[second].book

invariant oneBookPerEvent [loan/invariant/one-loan]
  for all first in happened(BookLent), second in happened(BookLent):
    first.loan = second.loan implies first.book = second.book

claim "A book that is not on the shelf is not available"
  premise not isOnShelf(book)
  conclusion available(book) is error
  proof external

claim "A due date is never before the loan"
  premise true
  conclusion not dueDate(now) < now
  proof external

claim "An unknown loan cannot be returned"
  premise loanId not in loans
  conclusion giveBack(loanId) is disabled
  proof external

claim "Lending a book that is already lent leaves it unchanged"
  premise not isOnShelf(book)
  conclusion lendIfFree(book, loan) = book
  proof pending

basis loan/standing
  "Only a member in good standing can borrow"
  applies library/loan/standing

basis loan/shelf
  "Only a book on the shelf can be lent"
  applies library/loan/shelf

basis loan/due
  "A loan has a due date"
  partial library/loan/due
           because "Only the computation of the date is covered."

basis loan/limit
  "A member has a limit on loans"
  stricter library/loan/limit
           because "The limit also applies to staff."

basis loan/reservation
  "A reserved book is lent only to its holder"
  applies library/loan/reservation

basis loan/invariant/one-loan
  "A loan is for one book"
  decision library/design/one-loan-per-book
