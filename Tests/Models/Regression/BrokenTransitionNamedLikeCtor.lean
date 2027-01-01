import Saniwa.Syntax

action lendOne
  "Builds the value that has the same name as a transition with an error"
  pick bookId in keys(books)
  generate ticket in tickets
  books[bookId] := books[bookId] with state : Lent(loanIdOf(ticket))

transition Lent (bookId : BookId) (loan : LoanId)
  books[bookId] := unknownRule(books[bookId], loan)
