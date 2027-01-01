import Saniwa.Syntax

event Lent { book : BookId } from lend

event Reserved { book : BookId } from reserve

rule isOnShelf (book : Book) : Bool
  "Reports whether the book is on the shelf"
  match book.state
    OnShelf => true
    Lent(_) => false

rule lend (book : Book) (bookId : BookId) : Lent or LendError
  "Lends a book that is on the shelf"
  require isOnShelf(book)
    else Reserved [names/shelf]
  ok Lent { book : bookId }

rule reserve (book : BookId) : Reserved
  "Records a reservation"
  Reserved { book : book }

basis names/shelf
  "Only a book on the shelf is lent"
  applies library/loan/shelf
