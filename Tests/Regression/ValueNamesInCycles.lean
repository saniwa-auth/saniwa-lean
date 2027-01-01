import Tests.Support
import Tests.Library

/--
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
-/
#guard_msgs in
isolated load_model "../Models/Regression/RecursionThroughValueName.lean"

/--
error: Book has no field title
---
error: this declaration is not checked, because the definition of markLent has an error
-/
#guard_msgs in
isolated load_model "../Models/Regression/ErrorBesideValueName.lean"

/-- error: undefined rule or function: unknownRule -/
#guard_msgs in
isolated load_model "../Models/Regression/BrokenTransitionNamedLikeCtor.lean"

#guard_msgs in
load_model "../Models/Regression/RuleWaitingForValueUser.lean"

open Saniwa.Model Subject

#guard (markLent default ⟨"l1"⟩).state == .Lent ⟨"l1"⟩
#guard Lent default ⟨"l1"⟩
