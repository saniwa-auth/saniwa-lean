import Saniwa.Syntax

event BookLost { book : BookId } from loseBook

rule plain (flag : Bool) : Bool
  "Returns the flag"
  flag

rule loseBook (book : BookId) : BookLost
  "Records that a book is lost"
  BookLost { book : book }

rule markLent (book : Book where book.state = OnShelf) (loan : LoanId) : Book
  "Marks a book on the shelf as lent"
  book with state : Lent(loan)

history BookLost

invariant lostOnce [loan/lost]
  for all first in happened(BookLost), second in happened(BookLost):
    first.book = second.book implies first = second

basis loan/lost
  "A book is lost once"
  decision library/design/one-loan-per-book
