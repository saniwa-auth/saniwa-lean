import Saniwa.Syntax

rule onShelf (book : Book) : Bool [bases/shelf]
  "Reports whether the copy is on the shelf"
  book.state = OnShelf

rule markedCase (book : Book) : Bool
  "Marks the result of a case"
  match book.state
    OnShelf => true [bases/shelf]
    Lent(_) => false

rule markedBody (flag : Bool) : Bool
  "Marks the body"
  flag [bases/body]

rule reservedCopies (copies : Set BookId) : Set BookId [bases/free]
  "Returns the copies to check"
  copies

rule echoFlag (flag : Bool) : Bool
  "Returns the flag"
  flag

rule wholeCondition (first : Bool) (second : Bool) : Bool or LendError
  "Marks the whole condition"
  require first and second
    else NotAvailable [bases/shelf]
  ok true

rule partOfAnd (first : Bool) (second : Bool) : Bool or LendError
  "Marks one side of and"
  require (first [bases/shelf]) and second
    else NotAvailable
  ok true

rule insideNot (flag : Bool) : Bool or LendError
  "Marks the inside of not"
  require not (flag [bases/limit])
    else LimitReached
  ok true

rule calledRule (book : Book) : Bool or LendError
  "Calls a rule that has a basis"
  require onShelf(book)
    else NotAvailable
  ok true

rule calledCaseRule (book : Book) : Bool or LendError
  "Calls a rule with a mark on a case"
  require markedCase(book)
    else NotAvailable
  ok true

rule calledBodyRule (flag : Bool) : Bool or LendError
  "Calls a rule with a mark on its body"
  require markedBody(flag)
    else NotAvailable
  ok true

rule basisInRange (copies : Set BookId) : Bool or LendError
  "Ranges over the result of a rule that has a basis"
  require for all book in reservedCopies(copies): book in copies
    else Reserved
  ok true

rule markInWhere (book : Book) (member : MemberId) : Bool or LendError
  "Marks the inside of where"
  require book.reservedFor is Some(holder) where (holder = member [bases/free])
    else Reserved
  ok true

rule markInIf (first : Bool) (second : Bool) : Bool or LendError
  "Marks the condition of if"
  require if first [bases/shelf] then second else false
    else NotAvailable
  ok true

rule markInBranch (first : Bool) (second : Bool) : Bool or LendError
  "Marks one branch of if"
  require if first then (second [bases/shelf]) else false
    else NotAvailable
  ok true

rule markLeftOfEquals (first : Bool) (second : Bool) : Bool or LendError
  "Marks the left side of equals"
  require (first [bases/shelf]) = second
    else NotAvailable
  ok true

rule markRightOfEquals (first : Bool) (second : Bool) : Bool or LendError
  "Marks the right side of equals"
  require first = (second [bases/shelf])
    else NotAvailable
  ok true

rule markInArgument (flag : Bool) : Bool or LendError
  "Marks an argument of a call"
  require echoFlag((flag [bases/shelf]))
    else NotAvailable
  ok true

rule callInArgument (book : Book) : Bool or LendError
  "Passes the result of a rule that has a basis"
  require echoFlag(onShelf(book))
    else NotAvailable
  ok true

basis bases/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf

basis bases/free
  "A reserved copy is not free"
  applies library/loan/reservation

basis bases/limit
  "A member has a limit on loans"
  applies library/loan/limit

basis bases/body
  "A member must be in good standing"
  applies library/loan/standing
