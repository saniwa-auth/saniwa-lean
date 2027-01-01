import Tests.Support
import Tests.Library

#guard_msgs in
isolated load_model "../Models/Regression/InstanceLikeNames.lean"

/--
error: markLent requires book.state = OnShelf for parameter book, but this is not established at this position.
Conditions known at this position:
  - flag
To fix: write "require book.state = OnShelf else <failure value>" before the call, or call markLent inside a match or if branch where book.state = OnShelf holds.
-/
#guard_msgs in
isolated load_model "../Models/Regression/LaterProofs.lean"

/--
error: markLent requires book.state = OnShelf for parameter book, but this is not established at this position.
Conditions known at this position:
  (none)
To fix: write "require book.state = OnShelf else <failure value>" before the call, or call markLent inside a match or if branch where book.state = OnShelf holds.
---
error: this declaration is not checked, because the definition of both has an error
-/
#guard_msgs in
isolated load_model "../Models/Regression/FailedRule.lean"

#guard_msgs in
isolated load_model "../Models/Regression/LetKeyCondition.lean"
