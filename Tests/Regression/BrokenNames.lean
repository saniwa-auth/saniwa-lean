import Tests.Support
import Tests.Library

/--
error: this declaration is not checked, because the definition of on Seen has an error
---
error: expected an expression
---
error: expected a type
---
error: this declaration is not checked, because the definition of broken has an error
-/
#guard_msgs in
isolated load_model "../Models/Regression/BrokenNames.lean"
