import Saniwa.Syntax
import Tests.Library

identifier ShelfId

rule isFirst (shelf : ShelfId) : Bool [model/shelf]
  "Reports whether the shelf is the first one"
  shelf = "a"

design_decision model/decision
  "The first shelf is named a"
  reason "The name is short"
  relates library/loan/shelf

basis model/shelf
  "A shelf has a name"
  applies library/loan/shelf
  decision library/design/one-loan-per-book
