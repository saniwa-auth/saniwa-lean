import Saniwa.Syntax

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

transition lendNamed (bookId : BookId) (loan : LoanId)
  let book = books[bookId]
  require books[bookId].state = OnShelf
  books[bookId] := markLent(book, loan)
