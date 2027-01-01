import Saniwa.Syntax

rule same (flag : Bool) : Bool
  "Returns the flag"
  flag [loan/flag]

basis loan/flag
  "The flag is returned"
  applies library/shared/id
