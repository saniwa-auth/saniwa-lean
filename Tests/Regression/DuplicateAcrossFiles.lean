import Tests.Support
import Tests.Library

load_model "../Models/Regression/DuplicateBasisFirst.lean"

/--
error: duplicate basis: twice/shelf
-/
#guard_msgs in
isolated load_model "../Models/Regression/DuplicateBasisSecond.lean"
