import Saniwa.Syntax

design_decision preservation/design/usage
  "The clock only advances"
  reason "A test of the imports that a proof module needs"

basis preservation/usage
  "The clock never runs backwards"
  decision preservation/design/usage

state
  ticks : Int = 0

action tick
  "The clock advances"
  ticks := ticks + 1

invariant ticksStayPositive [preservation/usage]
  0 <= ticks
