import Saniwa.Syntax

rule usesKeys (loans : Map LoanId Loan) : Set LoanId
  "Calls keys"
  keys(loans)

rule usesPut (table : Map Int Int) : Map Int Int
  "Calls put"
  put(table, 1, 2)

rule usesSeconds (lifetime : Duration) : Int
  "Calls seconds"
  seconds(lifetime)

rule usesSome (number : Int) : Bool
  "Calls Some without an expected type"
  Some(number) = None

invariant usesHappened [builtin/functions]
  happened(Loan) = happened(Loan)

rule bareCase (number : Int) : Marker
  "Gives a value to a case without one"
  keys(number)

basis builtin/functions
  "A loan has a due date"
  applies library/loan/due
