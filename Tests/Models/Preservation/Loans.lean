import Saniwa.Syntax

identifier BookId

identifier MemberId

identifier LoanId

identifier Ticket

union BookState
  OnShelf
  Lent(LoanId)

union LendError
  NotAvailable
  LimitReached
  Reserved

record Book
  state : BookState
  reservedFor : Option MemberId

record Loan
  book : BookId
  member : MemberId
  dueAt : Int

const loanPeriod : Duration [preservation/library]
  Duration(1209600)

duration Duration [preservation/library]

state
  books : Map BookId Book = {"atlas" => Book { state : OnShelf, reservedFor : None }}
  loans : Map LoanId Loan = {}
  members : Set MemberId = {"ann"}
  refusals : Set MemberId = {}
  clock : Int = 0

external loanIdOf (ticket : Ticket) : LoanId [preservation/library]
  "Derives the ID of a loan"

external withinLimit (member : MemberId) : Bool [preservation/library]
  "Reports whether the member can borrow one more book"

choices tickets : Set Ticket
  {"t1", "t2"}

event StandingChecked { member : MemberId, at : Int } from checkStanding

event BookLent { book : BookId, member : MemberId, loan : LoanId, at : Int } from lend

event LendRefused { book : BookId, member : MemberId } from lend

rule checkStanding (member : MemberId) (members : Set MemberId) (now : Int) : Option StandingChecked
  "Confirms that the member belongs to the library"
  if member in members [preservation/library]
    then Some(StandingChecked { member : member, at : now })
    else None

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

rule reservedByOther (book : Book) (member : MemberId) : Bool
  "Reports whether another member has reserved the book"
  match book.reservedFor
    Some(holder) => not holder = member [preservation/library]
    None         => false

rule lend (book : Book where book.state = OnShelf) (bookId : BookId) (loanId : LoanId) (now : Int)
    (checked : StandingChecked where checked.at = now)
    : BookLent or LendError records LendRefused
  "Lends a book to a member whose standing has been confirmed"
  require withinLimit(checked.member)
    else LimitReached [preservation/library]
  require not reservedByOther(book, checked.member)
    else Reserved record LendRefused { book : bookId, member : checked.member }
  ok BookLent { book : bookId, member : checked.member, loan : loanId, at : now }

history BookLent, LendRefused

on BookLent(lent)
  books[lent.book] := markedLent(books[lent.book], lent.loan)
  loans[lent.loan] := Loan { book : lent.book, member : lent.member, dueAt : dueDate(lent.at) }
  unchanged members, refusals, clock

on LendRefused(refused)
  refusals += refused.member
  unchanged books, loans, members, clock

rule markedLent (book : Book) (loan : LoanId) : Book
  "Lends the book only if it is on the shelf"
  match book.state
    OnShelf => markLent(book, loan)
    Lent(_) => book

rule dueDate (now : Int) : Int
  "Computes the due date of a loan made now"
  now + loanPeriod [preservation/library]

transition lendByEvents (bookId : BookId) (member : MemberId) (ticket : Ticket)
  let loanId = loanIdOf(ticket)
  let book = books[bookId]
  match checkStanding(member, members, clock)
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

transition giveBack (loanId : LoanId)
  let loan = loans[loanId]
  require books[loan.book].state = Lent(loanId)
  books[loan.book] := books[loan.book] with state : OnShelf

transition wait
  clock := clock + seconds(loanPeriod)

action borrow
  "A member borrows a book"
  pick bookId in keys(books)
  pick member in members
  generate ticket in tickets
  run lendByEvents(bookId, member, ticket)

action bringBack
  "A member returns a book"
  pick loanId in keys(loans)
  run giveBack(loanId)

action pass
  "Time passes"
  run wait()

invariant eventsAreRecorded [preservation/library]
  for all e in happened(BookLent) : e.loan in keys(loans) and loans[e.loan].book = e.book

invariant oneBookPerEvent [preservation/library]
  for all first in happened(BookLent), second in happened(BookLent) :
    first.loan = second.loan implies first.book = second.book

invariant lentBooksPointAtALoan [preservation/library]
  for all id in keys(books) : not (books[id].state is Lent(loan) where loan not in keys(loans))

invariant dueAfterStart [preservation/library]
  for all id in keys(loans) : 0 < loans[id].dueAt

invariant clockNeverNegative [preservation/library]
  0 <= clock

invariant refusedBooksWereReserved [preservation/library]
  for all e in happened(LendRefused) : e.member in refusals

basis preservation/library
  "The library keeps its records consistent"
  decision preservation/design/library
