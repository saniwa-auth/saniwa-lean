import Saniwa.Syntax

rule swapped (member : MemberId) : Bool
  "Compares a member with a number"
  withinLimit(member) and member < member

rule wrongArgument (book : BookId) : Bool
  "Passes a book to a function that takes a member"
  withinLimit(book)

rule wrongField (book : Book) : Bool
  "Reads a field that does not exist"
  book.title = book.state

rule wrongFailure (book : Book) : Book or LendError
  "Returns a failure that does not exist"
  match book.state
    OnShelf => error Missing
    Lent(_) => error NotAvailable
