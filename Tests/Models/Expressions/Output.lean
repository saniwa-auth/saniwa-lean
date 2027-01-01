import Saniwa.Syntax

rule boundary (now : Int) : Bool
  "Compares with each operator"
  now <= 600 or now > 1 and now >= 0

rule lifetime (given : Duration) : Bool
  "Uses a duration literal"
  seconds(given) <= seconds(Duration(600))

rule listed (lost : Set BookId) (wanted : BookId) : Bool
  "Uses a set literal and a quantifier"
  for some book in lost: book in {wanted}

rule lentAs (book : Book) (loanId : LoanId) : Bool
  "Tests a case that carries a value"
  book.state is Lent(loan) where loan = loanId

rule shelved (book : Book) : Bool
  "Marks a part of an expression"
  (book.state = OnShelf [output/shelf]) and book.reservedFor = None

rule flat (ticket : Ticket) : Int
  "Separates the failure cases"
  match parseMark(ticket)
    ok(_) => 0
    Unreadable => 1
    Foreign(mark) => mark.shelf

rule whole (ticket : Ticket) : Int
  "Receives the failure"
  match scanShelf(ticket)
    error(failure) => failure.shelf
    ok(_) => 0

transition shelve (ticket : Ticket)
  match scanShelf(ticket)
    ok book =>
      lost += book
    error failure =>
      clock := failure.shelf

transition take (loanId : LoanId)
  let loan = (loans[loanId] [output/shelf])
  lost += loan.book

action scan
  "A copy is scanned"
  pick ticket in tickets
  run shelve(ticket)

action writeOff
  "A copy is written off"
  pick loanId in keys(loans)
  run take(loanId)

basis output/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf
