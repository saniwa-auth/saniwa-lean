import Saniwa.Syntax

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

rule lendAnyway (book : Book) (loan : LoanId) : Book
  "Lends the book without looking at its state"
  markLent(book, loan)
