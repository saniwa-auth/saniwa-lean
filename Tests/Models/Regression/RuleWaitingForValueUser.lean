import Saniwa.Syntax

rule markLent (book : Book) (loan : LoanId) : Book
  "Builds the value while the rule with the same name waits for this rule"
  book with state : Lent(loan)

rule Lent (book : Book) (loan : LoanId) : Bool
  "Reports whether marking changes the book"
  not markLent(book, loan) = book
