import Tests.Support
import Tests.Vocabulary
import Tests.Sources.First
import Tests.Sources.Second

/--
error: duplicate actor: Reader
---
error: duplicate document ID: shared-rules
---
error: duplicate requirement ID: shared-rules/loan/card
---
error: duplicate design decision ID: library/shared/card
-/
#guard_msgs in
isolated load_model "../Models/Sources/Empty.lean"

/--
error: the intermediate representation cannot be written, because of a duplicate actor: Reader
-/
#guard_msgs in
show_ir
