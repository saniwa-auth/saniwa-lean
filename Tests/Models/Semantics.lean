import Saniwa.Syntax
import Tests.Library

rule copyOnShelf (book : Book) : Bool [semantics/shelf]
  "Reports whether the copy is on the shelf"
  match book.state
    OnShelf => true
    Lent(_) => false

rule copyLoan (book : Book) : Option LoanId
  "Returns the loan that holds the copy"
  match book.state
    OnShelf => None
    Lent(loan) => Some(loan)

rule copyReservedElsewhere (book : Book) (member : MemberId) : Bool
  "Reports whether another member has reserved the copy"
  match book.reservedFor
    Some(holder) => not holder = member [semantics/reservation]
    None => false

rule copyLendable (book : Book) (member : MemberId) (refused : Bool) : Book or LendError
  "Returns the copy if the member can borrow it"
  require copyOnShelf(book)
    else NotAvailable [semantics/shelf]
  require not copyReservedElsewhere(book, member)
    else Reserved [semantics/reservation]
  require not refused
    else LimitReached [semantics/limit]
  ok (book)

rule returnDate (now : Int) : Int
  "Computes the return date"
  now + loanPeriod [semantics/due]

rule latest (first : Int) (second : Int) : Int
  "Returns the later of two times"
  if first < second then second else first

rule copyHeldBy (book : Book) (member : MemberId) : Bool
  "Reports whether the member holds the reservation"
  book.reservedFor is Some(holder) where holder = member

rule newLoanRecord (bookId : BookId) (member : MemberId) (now : Int) : Loan
  "Creates the record of a loan"
  Loan { book : bookId, member : member, dueAt : returnDate(now) }

rule listedIn (lost : Set BookId) (bookId : BookId) : Bool
  "Uses a parameter that is named like a state variable"
  bookId in lost and bookId in lost

rule takesBoth (first : Bool) (second : Bool) : Bool
  "Combines two flags"
  (first implies second) and not second

transition takeBack (loanId : LoanId)
  let loan = loans[loanId]
  require books[loan.book].state = Lent(loanId)
  books[loan.book] := books[loan.book] with state : OnShelf
  lost += loan.book
    when loan.dueAt < clock

transition toggleReservation (bookId : BookId) (member : MemberId)
  let book = books[bookId]
  require member in members
  match book.reservedFor
    Some holder =>
      require holder = member
      books[bookId] := book with reservedFor : None
    None =>
      books[bookId] := book with reservedFor : Some(member)
      refusals += member
        when not withinLimit(member)

transition lendOut (bookId : BookId) (member : MemberId) (loanId : LoanId)
  let book = books[bookId]
  match copyLendable(book, member, member in refusals)
    ok free =>
      require loanId not in loans
      books[bookId] := free with state : Lent(loanId)
      loans[loanId] := newLoanRecord(bookId, member, clock)
      also(bookId)
    NotAvailable, Reserved => disabled
    LimitReached => tickets := tickets

transition catchUp (loanId : LoanId)
  let loan = loans[loanId]
  require desk.isOpen
  clock := latest(clock, loan.dueAt)
  desk := desk with isOpen : false

transition reclaim (bookId : BookId)
  match copyLoan(books[bookId])
    Some loanId =>
      require loanId in loans
      books[bookId] := books[bookId] with state : OnShelf
    None => disabled

transition shelveFound (bookId : BookId)
  let book = books[bookId]
  books[bookId] := book with state : OnShelf

transition relayShelve (bookId : BookId)
  run shelveFound(bookId)

transition markFound (bookId : BookId)
  require bookId in lost
  books[bookId] := books[bookId] with reservedFor : None

transition relayFound (bookId : BookId)
  match books[bookId].reservedFor
    Some holder => run markFound(bookId)
    None => disabled

action bringIn
  "A copy comes back"
  pick loanId in keys(loans)
  run takeBack(loanId)

action reserveCopy
  "A member reserves a copy or cancels the reservation"
  pick bookId in keys(books)
  pick member in members
  run toggleReservation(bookId, member)

action borrowCopy
  "A member borrows a copy"
  pick bookId in keys(books)
  pick member in members
  generate ticket in tickets
  let fresh = loanIdOf(ticket)
  run lendOut(bookId, member, fresh)

attacker action stashCopy
  "An attacker borrows a copy and hides it"
  pick bookId in keys(books)
  pick member in members
  generate ticket in tickets
  run lendOut(bookId, member, loanIdOf(ticket)) also (hidden) {
    match books[hidden].reservedFor
      Some holder =>
        refusals += holder
        lost += hidden
      None => lost += hidden }

action moveTime
  "Time passes until a loan is due"
  pick loanId in keys(loans)
  run catchUp(loanId)

action recoverCopy
  "Shelves a lent copy whose loan is known"
  pick bookId in keys(books)
  run reclaim(bookId)

action sweepLost
  "Shelves a lost copy through another transition"
  pick bookId in lost
  run relayShelve(bookId)

action releaseFound
  "Releases the reservation of a found copy"
  pick bookId in keys(books)
  run relayFound(bookId)

action closeDesk
  "The desk closes"
  require desk.isOpen
  desk := desk with isOpen : false
  clock := returnDate(clock)

action welcomeHolder
  "The holder of a reservation becomes a member"
  pick bookId in keys(books)
  let book = books[bookId]
  match book.reservedFor
    Some holder =>
      members += holder
    None => disabled

invariant loansMatchShelves [semantics/invariant]
  for all loanId in keys(loans):
    books[loans[loanId].book].state = Lent(loanId)

invariant refusedStayMembers [semantics/invariant]
  for all member in refusals:
    member in members and member in members

invariant holdersAreMembers [semantics/invariant]
  for all first in keys(books), second in keys(books):
    books[first].reservedFor = books[second].reservedFor implies first = second

basis semantics/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf

basis semantics/reservation
  "A reserved copy is lent only to its holder"
  applies library/loan/reservation

basis semantics/limit
  "A member has a limit on loans"
  applies library/loan/limit

basis semantics/due
  "A loan has a due date"
  applies library/loan/due

basis semantics/invariant
  "A loan is for one copy"
  decision library/design/one-loan-per-book
