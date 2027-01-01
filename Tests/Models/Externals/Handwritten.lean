import Saniwa.Syntax

external deskOpen (member : MemberId) : Bool [catalogue/default]
  "Reports whether the desk serves the member"

external findLoan (ticket : Ticket) : LoanId or LendError [catalogue/default]
  "Finds the loan of a ticket"

rule deskServes (member : MemberId) : Bool
  "Uses a handwritten function and a declared one"
  inGoodStanding(member) and deskOpen(member)

rule loanOfTicket (ticket : Ticket) : LoanId or LendError
  "Returns the loan of a ticket"
  match findLoan(ticket)
    ok(loan) => ok (loan)
    error(failure) => error NotAvailable

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
