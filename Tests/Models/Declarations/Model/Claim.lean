import Saniwa.Syntax

rule isOpen (flag : Bool) : Bool
  "Reports whether the desk is open"
  flag

claim "A shut desk is not open"
  premise isShut(flag)
  conclusion not isOpen(flag)
  proof pending
