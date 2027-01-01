import Saniwa.Syntax

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

rule installable (book : Book) : Bool
  "Reports whether the book is on the shelf"
  book.state = OnShelf

rule match_1 (book : Book) : Bool
  "Reports whether the book is on the shelf"
  book.state = OnShelf

rule install (book : Book) (loan : LoanId) : Book
  "Lends the book if it is on the shelf"
  if installable(book) then markLent(book, loan) else book

rule numbered (book : Book) (loan : LoanId) : Book
  "Lends the book if it is on the shelf"
  if match_1(book) then markLent(book, loan) else book
