import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/RuleNamedLikeCtor.lean"

open Saniwa.Model Subject

#guard usesLater false
#guard lentState ⟨"l1"⟩ == .Lent ⟨"l1"⟩
#guard Reserved ⟨"l1"⟩ == .Lent ⟨"l1"⟩
#guard (shelve ⟨"b1"⟩ default).isSome
