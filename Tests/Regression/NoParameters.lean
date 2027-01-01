import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/NoParameters.lean"

open Saniwa.Model Subject

#guard opening.open
#guard (dimming.map (·.open)) == some true
#guard closing matches .ok _
