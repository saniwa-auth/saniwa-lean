import Saniwa.Syntax

rule based (flag : Bool) : Bool [bases/shelf]
  "Returns the flag"
  flag

rule bothParts (a : Bool) (b : Bool) : Bool or LendError
  "Needs both parts"
  require (a [bases/shelf]) and (b [bases/free])
    else NotAvailable
  ok true

rule eitherPart (a : Bool) (b : Bool) : Bool or LendError
  "Needs one of the parts"
  require (a [bases/shelf]) or (b [bases/free])
    else NotAvailable
  ok true

rule negatedPart (a : Bool) : Bool or LendError
  "Needs the part to be false"
  require not (a [bases/limit])
    else LimitReached
  ok true

rule impliedPart (a : Bool) (b : Bool) : Bool or LendError
  "Needs the second part when the first holds"
  require (a [bases/shelf]) implies (b [bases/free])
    else NotAvailable
  ok true

rule nestedParts (a : Bool) (b : Bool) (c : Bool) : Bool or LendError
  "Nests the parts"
  require not ((a [bases/shelf]) and not based(b)) or (c [bases/free])
    else NotAvailable
  ok true

rule calledPart (a : Bool) (b : Bool) : Bool or LendError
  "Joins a call and a marked part"
  require based(a) and (b [bases/free])
    else NotAvailable
  ok true

rule quantifiedPart (members : Set MemberId) (member : MemberId) : Bool or LendError
  "Marks the body of a quantifier"
  require for all other in members: (other = member [bases/limit])
    else LimitReached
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
