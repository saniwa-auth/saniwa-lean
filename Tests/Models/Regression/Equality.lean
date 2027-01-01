import Saniwa.Syntax

event Noted { book : BookId } from note

event Refused { book : BookId } from note

rule same (book : Book) : Book or LendError
  "Returns the book"
  require true
    else NotAvailable [equal/rule]
  ok book

rule equalResults (book : Book) : Bool
  "Compares two results that can fail"
  same(book) = same(book)

rule note (book : BookId) : Noted or LendError records Refused
  "Notes a copy"
  require true
    else Reserved [equal/rule] record Refused { book : book }
  ok Noted { book : book }

rule equalOutcomes (book : BookId) : Bool
  "Compares two results that record an event"
  note(book) = note(book)

basis equal/rule
  "Every copy can be noted"
  applies library/loan/shelf
