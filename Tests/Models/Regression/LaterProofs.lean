import Saniwa.Syntax

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

rule lendTwice (book : Book) (loan : LoanId) (flag : Bool) : Book
  "Only the first call lacks its condition"
  if flag then markLent(book, loan)
    else (if book.state = OnShelf then markLent(book, loan) else book)
