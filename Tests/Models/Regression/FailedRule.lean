import Saniwa.Syntax

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

rule both (book : Book) (loan : LoanId) : Book
  "Lacks the condition"
  markLent(book, loan)

rule user (book : Book) (loan : LoanId) : Book
  "Calls the rule that has an error"
  both(book, loan)
