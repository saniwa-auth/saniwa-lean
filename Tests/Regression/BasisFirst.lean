import Saniwa.Load
import Tests.Library

rule firstHolds (flag : Bool) : Bool [shared/title]
  "Returns the flag"
  flag

basis shared/title
  "The first title"
  applies library/loan/shelf
