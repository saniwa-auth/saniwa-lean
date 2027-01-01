import Tests.Support
import Tests.Vocabulary

/--
error: no requirement IDs are registered, so library/loan/shelf cannot be checked. Register the IDs with register_requirement_ids in a Lean module and import it before loading the model
---
error: no design decision IDs are registered, so library/design/one-loan-per-book cannot be checked. Register the IDs with register_decision_ids in a Lean module and import it before loading the model
-/
#guard_msgs in
isolated load_model "../Models/Errors/Basis.lean"

register_requirement_ids library/loan/shelf

/--
error: no design decision IDs are registered, so library/design/one-loan-per-book cannot be checked. Register the IDs with register_decision_ids in a Lean module and import it before loading the model
-/
#guard_msgs in
isolated load_model "../Models/Errors/Basis.lean"
