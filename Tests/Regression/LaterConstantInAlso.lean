import Tests.Support

register_decision_ids catalogue/design/default

#guard_msgs in
load_model "../Models/Regression/LaterConstantInAlso.lean"

open Saniwa.Model Subject

#guard (auditFirstShelf World.initial).map (·.audited.contains ⟨"main"⟩) == some true
