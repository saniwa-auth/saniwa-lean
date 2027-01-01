import Tests.Support

register_decision_ids catalogue/design/default

#guard_msgs in
load_model "../Models/Regression/ClaimVariableFirstLoad.lean"

/--
error: the claim "Every shelf is a shelf" uses firstShelf as one of its variables. Declare firstShelf before the claim
-/
#guard_msgs in
isolated load_model "../Models/Regression/ClaimConstantSecondLoad.lean"

/--
error: the claim "Every other shelf is a shelf" uses other as one of its variables. Declare other before the claim
-/
#guard_msgs in
isolated load_model "../Models/Regression/ClaimStateSecondLoad.lean"
