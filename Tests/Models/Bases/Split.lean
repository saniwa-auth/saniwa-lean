import Saniwa.Syntax

rule lendableSplit (book : Book) (refused : Bool) : Book or LendError
  "Checks each condition on its own line"
  require onShelf(book)
    else NotAvailable
  require not refused
    else NotAvailable [bases/limit]
  ok (book)
