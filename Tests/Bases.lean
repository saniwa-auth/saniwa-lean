import Tests.Support
import Tests.Library

open Saniwa.Model

/--
error: this condition has no basis. Write [ID], or call a rule that has a basis
---
error: this condition has no basis. Write [ID], or call a rule that has a basis
---
error: this condition has no basis. Write [ID], or call a rule that has a basis
---
error: this condition has no basis. Write [ID], or call a rule that has a basis
---
error: this condition has no basis. Write [ID], or call a rule that has a basis
---
error: this condition has no basis. Write [ID], or call a rule that has a basis
-/
#guard_msgs in
isolated load_model "Models/Bases/Rejected.lean"

load_model "Models/Bases/Accepted.lean"

#guard (Subject.bothParts true true) == .ok true
#guard (Subject.bothParts true false) == .error .NotAvailable
