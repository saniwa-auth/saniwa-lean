import Saniwa.Preservation
import Tests.Preservation.Ids

/--
error: the model has no state block, so it has no initial state. Declare the state with "state" and give every variable an initial value
-/
#guard_msgs in
#model_obligations

state
  ticks : Int = 0

basis preservation/clock
  "The clock starts at zero"
  decision preservation/design/library

/-- error: the model declares no invariant, so there is nothing to prove -/
#guard_msgs in
#model_obligations

/-- error: the model declares no invariant, so there is nothing to prove -/
#guard_msgs in
#check_model

invariant ticksStayPositive [preservation/clock]
  0 <= ticks

/--
error: the model declares no action, so no step could break an invariant. Declare an action
-/
#guard_msgs in
#model_obligations

/--
error: the model declares no action, so no step could break an invariant. Declare an action
-/
#guard_msgs in
prove_obligations

/--
error: the model declares no action, so no step could break an invariant. Declare an action
-/
#guard_msgs in
#check_model

action tick
  "The clock advances"
  ticks := ticks + 1

/--
error: the obligations are not generated. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
prove_obligations

/--
error: an obligation has no proof: Obligation.ticksStayPositive.initial
---
error: an obligation has no proof: Obligation.ticksStayPositive.tick
---
error: the obligations are not generated. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
#check_model

def Obligation.ticksStayPositive.tick : Prop := True

theorem forged : Obligation.ticksStayPositive.tick := trivial

/--
error: an obligation has no proof: Obligation.ticksStayPositive.initial
---
error: an obligation has no proof: Obligation.ticksStayPositive.tick
---
error: the model changed after #model_obligations, or other declarations use these names, so these declarations are missing or do not match the current model: Obligation.ticksStayPositive.initial, Obligation.ticksStayPositive.tick, Reachable. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
#check_model

action initial
  "Named like the first state"
  ticks := 0

/--
error: the action initial cannot be used, because the generated Reachable predicate uses this name. Rename the action
-/
#guard_msgs in
#model_obligations
