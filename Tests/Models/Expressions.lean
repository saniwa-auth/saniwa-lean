import Saniwa.Syntax

rule holdCurrent (placedAt : Int) (now : Int) : Bool
  "Reports whether a hold is still current"
  now <= placedAt + Duration(600)

rule holdExpired (placedAt : Int) (now : Int) : Bool
  "Reports whether a hold has expired"
  now > placedAt + Duration(600)

rule holdEarly (placedAt : Int) (now : Int) : Bool
  "Reports whether a hold has not reached its last second"
  now < placedAt + Duration(600)

rule holdAged (placedAt : Int) (now : Int) : Bool
  "Reports whether a hold has reached its last second"
  now >= placedAt + Duration(600)

rule holdWithin (placedAt : Int) (now : Int) (lifetime : Duration) : Bool
  "Reports whether a hold is within a lifetime"
  now <= placedAt + seconds(lifetime)

rule longLifetime (lifetime : Duration) : Bool
  "Reports whether a lifetime is at least ten minutes"
  seconds(lifetime) >= seconds(Duration(600)) or lifetime = Duration(0)

rule largest (now : Int) : Int
  "Adds the largest number"
  now + 9007199254740991

rule andThenOr (a : Bool) (b : Bool) (c : Bool) : Bool
  "Mixes and before or"
  a and b or c

rule orThenAnd (a : Bool) (b : Bool) (c : Bool) : Bool
  "Mixes or before and"
  a or b and c

rule notThenOr (a : Bool) (b : Bool) : Bool
  "Mixes not and or"
  not a or b

rule orThenImplies (a : Bool) (b : Bool) (c : Bool) : Bool
  "Mixes or before implies"
  a or b implies c

rule impliesThenOr (a : Bool) (b : Bool) (c : Bool) : Bool
  "Mixes implies before or"
  a implies b or c

rule comparesThenOr (first : Int) (second : Int) : Bool
  "Mixes comparisons and or"
  first + 1 <= second or first > second + 1 and first >= 0

rule wanted (lost : Set BookId) (bookId : BookId) : Bool
  "Reports whether some lost copy is the wanted one"
  for some book in lost: book = bookId

rule overlapping (first : Set BookId) (second : Set BookId) : Bool
  "Reports whether two sets share a copy"
  for some x in first, y in second: x = y or x = y

rule eitherMember (member : MemberId) (first : MemberId) (second : MemberId) : Bool
  "Reports whether the member is one of two"
  member in {first, second}

rule smallCount (count : Int) : Bool
  "Reports whether a count is small"
  count in {1, 2, 3} and count not in {2}

rule unlent (book : Book) : Bool
  "Reports whether the state is one of the listed states"
  book.state in {OnShelf}

rule holdsLoan (book : Book) (loanId : LoanId) : Bool
  "Reports whether the copy is lent under the loan"
  book.state is Lent(loan) where loan = loanId

rule reservedBy (book : Book) (member : MemberId) : Bool
  "Reports whether the member holds the reservation"
  book.reservedFor is Some(holder) where holder = member

rule freeCopy (book : Book) : Bool
  "Reports whether the copy is free"
  (book.state = OnShelf [expressions/shelf]) and (book.reservedFor = None [expressions/free])

rule lendable (book : Book) (refused : Bool) : Book or LendError
  "Returns the copy if it can be lent"
  require (book.state = OnShelf [expressions/shelf])
    else NotAvailable
  require not refused
    else LimitReached [expressions/limit]
  ok (book)

rule refusalLevel (book : Book) (refused : Bool) : Int
  "Numbers the outcome of lending"
  match lendable(book, refused)
    ok(_) => 0
    NotAvailable => 1
    Reserved => 2
    LimitReached => 3

rule lentAnyway (book : Book) (refused : Bool) : Bool
  "Reports whether lending fails only because of the limit"
  match lendable(book, refused)
    ok(free) => free.state = OnShelf [expressions/shelf]
    error(failure) => failure = LimitReached [expressions/limit]

rule markedBook (ticket : Ticket) : Option BookId
  "Returns the copy that the mark names"
  match parseMark(ticket)
    ok(book) => Some(book)
    Unreadable => None
    Foreign(_) => None

rule markShelf (ticket : Ticket) : Int
  "Returns the shelf of a foreign mark"
  match parseMark(ticket)
    ok(_) => 0
    Unreadable => 1
    Foreign(mark) => mark.shelf

rule unreadable (ticket : Ticket) : Bool
  "Reports whether the mark cannot be read"
  match parseMark(ticket)
    ok(_) => false
    error(failure) => failure = Unreadable

rule scannedShelf (ticket : Ticket) : Int
  "Returns the shelf of a failed scan"
  match scanShelf(ticket)
    ok(_) => 0
    error(failure) => failure.shelf

rule scanFailed (ticket : Ticket) : Bool
  "Reports whether the scan failed"
  match scanShelf(ticket)
    ok(_) => false
    error(_) => true

transition reportMarked (ticket : Ticket)
  match parseMark(ticket)
    ok book =>
      require book in keys(books)
      lost += book
    Unreadable => disabled
    Foreign mark =>
      clock := mark.shelf

transition reportUnread (ticket : Ticket)
  match parseMark(ticket)
    ok book => disabled
    error failure =>
      require failure = Unreadable or clock >= 9
      tickets := {}

transition reportScanned (ticket : Ticket)
  match scanShelf(ticket)
    ok book =>
      lost += book
    error failure =>
      clock := failure.shelf

transition enrol (first : MemberId) (second : MemberId)
  require first in members or second in members
  require for some member in members: member = first or member = second
  members := {first, second}
  refusals := {}

transition settle (loanId : LoanId)
  let loan = (loans[loanId] [expressions/free])
  require (loan.dueAt <= clock [expressions/limit])
  lost += loan.book

action scanMark
  "A mark is read"
  pick ticket in tickets
  run reportMarked(ticket)

action discardMark
  "An unreadable mark is discarded"
  pick ticket in tickets
  run reportUnread(ticket)

action scanAtShelf
  "A copy is scanned at the shelf"
  pick ticket in tickets
  run reportScanned(ticket)

action enrolPair
  "Two members replace the register"
  pick first in members
  pick second in members
  run enrol(first, second)

action settleLoan
  "A due copy is written off"
  pick loanId in keys(loans)
  run settle(loanId)

invariant dueNotNegative [expressions/limit]
  for all loanId in keys(loans):
    loans[loanId].dueAt > 0 or clock >= 9

invariant somebodyCanReturn [expressions/free]
  (for some member in members: member in refusals) or refusals = {}

basis expressions/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf

basis expressions/free
  "A reserved copy is not free"
  applies library/loan/reservation

basis expressions/limit
  "A member has a limit on loans"
  applies library/loan/limit
