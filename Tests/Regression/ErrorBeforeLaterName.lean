import Tests.Support

/--
error: type mismatch: this position needs Bool, but the expression is Int
---
error: this declaration is not checked, because the definition of repeats has an error
---
error: this declaration is recursive. Recursive definitions are not allowed
-/
#guard_msgs in
isolated load_model "../Models/Regression/ErrorBeforeLaterName.lean"
