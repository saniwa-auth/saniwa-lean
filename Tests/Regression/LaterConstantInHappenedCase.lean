import Tests.Support

register_decision_ids catalogue/design/default

#guard_msgs in
load_model "../Models/Regression/LaterConstantInHappenedCase.lean"

open Saniwa.Model Subject

#guard isFirstDay (.happened 1)
#guard !isFirstDay (.happened 2)
