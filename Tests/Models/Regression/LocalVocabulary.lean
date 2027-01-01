import Saniwa.Syntax

event Seen { book : BookId } from see

event Refused { book : BookId } from see

rule mk (now : Int) : Err
  "Builds a value that carries a time"
  Blocked(now)

rule shift (span : Span) (start : Int) : Span
  "Updates a field whose name is a reserved word"
  span with from : start

rule see (flag : Bool) (book : BookId) : Seen or Err records Refused
  "Searches and records a refusal"
  require flag
    else Plain [local/flag] record Refused { book : book }
  ok Seen { book : book }

transition note (bookId : BookId) (flag : Bool)
  match see(flag, bookId)
    ok seen => noted += seen.book
    Plain refused => noted += refused.book
    Blocked moment => clock := moment

claim "A refused search is an error"
  premise true
  conclusion see(false, book) is error
  proof external

claim "An allowed search is not an error"
  premise true
  conclusion not (see(true, book) is error)
  proof external

basis local/flag
  "The search is allowed by the flag"
  applies library/loan/shelf
