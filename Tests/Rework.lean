import Tests.Support
import Tests.Library

/--
error: no statement that updates a state variable is allowed before "run"
---
error: "run" is not allowed inside the additional updates
-/
#guard_msgs in
isolated load_model "Models/Rework/RunInAlso.lean"

/--
error: reportCopy also updates lost, so the additional updates cannot write it
-/
#guard_msgs in
isolated load_model "Models/Rework/AlsoOverlap.lean"

/--
error: "also(...)" appears twice on the same path
---
error: "also(...)" appears twice on the same path
---
error: "also(...)" receives values of different types
-/
#guard_msgs in
isolated load_model "Models/Rework/AlsoPaths.lean"

/--
error: "apply" is allowed only in a transition
---
error: "apply" is allowed only in a transition
-/
#guard_msgs in
isolated load_model "Models/Rework/Apply.lean"

/--
error: the name duplicates a state variable: refusals
---
error: the name duplicates a state variable: books
---
error: the name duplicates a state variable: loans
---
error: the name duplicates a state variable: clock
---
error: the name duplicates a state variable: members
---
error: the name duplicates a state variable: tickets
---
error: the name duplicates a state variable: lost
---
error: the name duplicates a state variable: desk
---
error: the name duplicates a state variable: refusals
---
error: the name duplicates a state variable: books
-/
#guard_msgs in
isolated load_model "Models/Rework/LetShadowsState.lean"

/--
error: the success type and the records type are the same event: CopyChecked
-/
#guard_msgs in
isolated load_model "Models/Rework/SameEvent.lean"
