import Tests.Support
import Tests.Library

/--
error: expected a type
-/
#guard_msgs in
load_model "../Models/Regression/IndentedHeadWord.lean"

#guard Subject.fine true
