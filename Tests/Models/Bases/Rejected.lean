import Saniwa.Syntax

rule onShelf (book : Book) : Bool [bases/shelf]
  "Reports whether the copy is on the shelf"
  book.state = OnShelf

rule throughOnShelf (book : Book) : Bool
  "Has no mark of its own"
  onShelf(book)

rule echoFlag (flag : Bool) : Bool
  "Returns the flag"
  flag

rule plainCondition (flag : Bool) : Bool or LendError
  "Has a condition without a basis"
  require flag
    else NotAvailable
  ok true

rule plainParts (first : Bool) (second : Bool) : Bool or LendError
  "Has two parts without a basis"
  require first and not second
    else NotAvailable
  ok true

rule plainQuantifier (members : Set MemberId) (member : MemberId) : Bool or LendError
  "Has a quantifier without a basis"
  require for some other in members: other = member
    else NotAvailable
  ok true

rule plainCall (flag : Bool) : Bool or LendError
  "Calls a rule without a basis"
  require echoFlag(flag)
    else NotAvailable
  ok true

rule indirectCall (book : Book) : Bool or LendError
  "Calls a rule whose callee has the basis"
  require throughOnShelf(book)
    else NotAvailable
  ok true

basis bases/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf
