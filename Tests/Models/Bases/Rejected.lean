import Saniwa.Syntax

rule based (flag : Bool) : Bool [bases/shelf]
  "Returns the flag"
  flag

rule secondUnmarked (a : Bool) (b : Bool) : Bool or LendError
  "Leaves the second part without a basis"
  require (a [bases/shelf]) and b
    else NotAvailable
  ok true

rule firstUnmarked (a : Bool) (b : Bool) : Bool or LendError
  "Leaves the first part without a basis"
  require a or (b [bases/shelf])
    else NotAvailable
  ok true

rule negatedUnmarked (a : Bool) : Bool or LendError
  "Negates a part without a basis"
  require not a
    else NotAvailable
  ok true

rule callAndUnmarked (a : Bool) (b : Bool) : Bool or LendError
  "Joins a call and a part without a basis"
  require based(a) and b
    else NotAvailable
  ok true

rule nestedUnmarked (a : Bool) (b : Bool) : Bool or LendError
  "Nests a part without a basis"
  require not ((a [bases/shelf]) and not b) or based(a)
    else NotAvailable
  ok true

rule quantifiedUnmarked (members : Set MemberId) (member : MemberId) : Bool or LendError
  "Leaves the body of a quantifier without a basis"
  require for some other in members: other = member
    else NotAvailable
  ok true

basis bases/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf
