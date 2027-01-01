import Saniwa.Syntax

rule shelfOnly (book : Book) : Bool
  "Handles only one state"
  match book.state
    OnShelf => true

rule available (book : Book) : Book or LendError
  "Returns the book if it can be lent"
  match book.state
    OnShelf => ok (book)
    Lent(_) => error NotAvailable

transition lendOne (bookId : BookId)
  match available(books[bookId])
    ok free =>
      books[bookId] := free
    NotAvailable => disabled
