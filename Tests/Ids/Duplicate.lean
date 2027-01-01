import Tests.Support
import Tests.Vocabulary
import Tests.Ids.First
import Tests.Ids.Second

/--
error: duplicate requirement ID: library/shared/id
-/
#guard_msgs in
register_requirement_ids library/shared/id

/--
error: duplicate design decision ID: library/shared/id
-/
#guard_msgs in
register_decision_ids library/shared/id library/shared/id

/--
error: requirement ID is registered more than once: library/shared/id
-/
#guard_msgs in
isolated load_model "../Models/Errors/SharedId.lean"
