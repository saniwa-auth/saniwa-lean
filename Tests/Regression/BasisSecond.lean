import Saniwa.Load
import Tests.Library

rule secondHolds (flag : Bool) : Bool [shared/title]
  "Returns the flag"
  flag

basis shared/title
  "The second title"
  applies library/loan/limit
