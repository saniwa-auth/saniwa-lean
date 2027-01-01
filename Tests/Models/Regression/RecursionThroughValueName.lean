import Saniwa.Syntax

rule usesLent (flag : Bool) : Bool
  "Calls the rule that is named like a value"
  Lent(flag)

rule Lent (flag : Bool) : Bool
  "Calls the rule that calls it"
  usesLent(flag)
