import Saniwa.Syntax

rule same (flag : Bool) : Bool
  "Returns the flag"
  flag [loan/absent]

basis loan/unused
  "No rule uses this"
  applies library/loan/shelf

basis loan/unused
  "The same basis again"
  applies library/loan/shelf
