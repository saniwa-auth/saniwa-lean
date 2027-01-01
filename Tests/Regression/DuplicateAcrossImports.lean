import Tests.Support
import Tests.Regression.BasisFirst
import Tests.Regression.BasisSecond
import Tests.Regression.GroupFirst
import Tests.Regression.GroupSecond

/--
error: duplicate basis: shared/title
---
error: duplicate group: shelves
-/
#guard_msgs in
isolated load_model "../Models/Regression/Unrelated.lean"

/--
error: the intermediate representation cannot be written, because of a duplicate basis: shared/title
-/
#guard_msgs in
show_ir
