import Saniwa.Syntax

rule isOpen (flag : Bool) : Bool [model/open]
  "Reports whether the desk is open"
  flag

design_decision model/decision
  "The desk can be open"
  reason "Readers visit it"

basis model/open
  ""
  decision model/decision
