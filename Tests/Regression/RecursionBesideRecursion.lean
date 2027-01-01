import Tests.Support

/--
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is not checked, because the definition of returns has an error
---
error: undefined rule or function: first
---
error: undefined rule or function: second
-/
#guard_msgs in
isolated load_model "../Models/Regression/RecursionBesideRecursion.lean"
