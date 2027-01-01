import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/Equality.lean"

open Saniwa.Model Subject

#guard equalResults default
#guard equalOutcomes ⟨"b1"⟩
