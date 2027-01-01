import Tests.Support
import Tests.Library

/--
error: an event field cannot have the type of an event: Checked
-/
#guard_msgs in
isolated load_model "../Models/Regression/EventInEvent.lean"
