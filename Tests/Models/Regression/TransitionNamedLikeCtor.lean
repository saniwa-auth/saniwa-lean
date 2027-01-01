import Saniwa.Syntax

claim "Lending can be disabled"
  premise true
  conclusion Lent(bookId, loan) is disabled
  proof pending

rule markLent (book : Book) (loan : LoanId) : Book
  "Marks a book as lent"
  book with state : Lent(loan)

transition Lent (bookId : BookId) (loan : LoanId)
  books[bookId] := markLent(books[bookId], loan)
