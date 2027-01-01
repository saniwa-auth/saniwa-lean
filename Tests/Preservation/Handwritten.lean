import Saniwa.Preservation
import Tests.Preservation.Ids

structure Saniwa.Model.World where
  ticks : Int

basis preservation/clock
  "The clock never runs backwards"
  decision preservation/design/library

invariant ticksStayPositive [preservation/clock]
  0 <= ticks

action tick
  "The clock advances"
  ticks := ticks + 1

/--
error: the model has no state block, so it has no initial state. Declare the state with "state" and give every variable an initial value
-/
#guard_msgs in
#check_model

/-- error: type mismatch: this position needs Int, but the expression is Bool -/
#guard_msgs in
invariant brokenInvariant [preservation/clock]
  true <= ticks

/--
error: the model is not complete, because these declarations have errors: brokenInvariant
-/
#guard_msgs in
#check_model
