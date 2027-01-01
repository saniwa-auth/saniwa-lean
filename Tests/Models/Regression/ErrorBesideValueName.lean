import Saniwa.Syntax

rule markLent (book : Book) (loan : LoanId) : Book
  "Has an error beside the value that is named like a waiting rule"
  book with title : Lent(loan)

rule Lent (book : Book) (loan : LoanId) : Bool
  "Reports whether marking changes the book"
  not markLent(book, loan) = book
