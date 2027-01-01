import Saniwa.Syntax

rule mistakenFirst (flag : Bool) : Bool
  "Has an error before a call of a rule that has an error"
  (flag = 1) and repeats(flag)

rule mistakenAlone (flag : Bool) : Bool
  "Has an error before a call of a rule that is correct"
  (flag = 1) and correct(flag)

rule repeats (flag : Bool) : Bool
  "Calls itself"
  repeats(flag)

rule correct (flag : Bool) : Bool
  "Returns the flag"
  flag
