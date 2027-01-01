import Saniwa.Syntax

rule usesLater (flag : Bool) : Bool
  "Calls a rule that is named like a value and is defined later"
  Lent(flag)

rule Lent (flag : Bool) : Bool
  "Inverts the flag"
  not flag

rule lentState (loan : LoanId) : BookState
  "Builds the value that has the same name"
  Lent(loan)

rule Reserved (loan : LoanId) : BookState
  "Constructs a value inside a rule that is named like another value"
  Lent(loan)

transition shelve (bookId : BookId)
  run OnShelf(bookId)

transition OnShelf (bookId : BookId)
  books[bookId] := books[bookId] with state : OnShelf
