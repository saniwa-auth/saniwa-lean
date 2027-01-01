import Saniwa.Syntax

rule shifted (flag : Bool) : Bool
   "Returns the flag"
  flag

rule split (book : Book) : Bool
  "Reports whether the book is on the shelf"
  match book.state
     OnShelf => true
    Lent(_) => false

rule halves (book : Book) : Book
  "Reserves the book for nobody"
  book with reservedFor :
  None

rule uneven (book : BookId) (member : MemberId) (now : Int) : Loan
  "Builds a loan"
  Loan { book : book,
    member : member,
      dueAt : now + loanPeriod }
