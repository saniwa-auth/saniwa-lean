import Saniwa.Syntax

rule mirrorFlag (flag : Bool) : Bool
  "Returns the flag as it is"
  flag

claim "A mirrored flag is unchanged"
  premise true
  conclusion mirrorFlag(flag) = flag
  proof external
