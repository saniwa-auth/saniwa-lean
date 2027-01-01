import Saniwa.Syntax

rule lendableJoined (book : Book) (refused : Bool) : Book or LendError
  "Checks both conditions on one line"
  require onShelf(book) and not refused
    else NotAvailable
  ok (book)
