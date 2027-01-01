import Saniwa.Syntax

rule same (flag : Bool) : Bool
  "Returns the flag"
  flag [loan/flag]

basis loan/flag
  "The flag is returned"
  applies library/loan/unknown
  decision library/design/unknown library/loan/shelf
