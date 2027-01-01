import Saniwa.Syntax

rule other (flag : Bool) : Bool
  "Returns the flag"
  flag [loan/typo]

basis loan/typo
  "Misspelled references"
  applies library-catalog/loan/chlid
  decision library/design/catalgo
  applies library/loan/shelv
