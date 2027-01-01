import Saniwa.Preservation
import Tests.Support
import Tests.Preservation.Ids

#guard_msgs in
load_model "../Models/Preservation/Terminal.lean"

open Saniwa.Model

/-- info: generated 4 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

set_option Elab.async true

/--
info: proved 3 of 4 obligations
not proved:
  Obligation.borrowersAreMembers.borrowUnchecked
-/
#guard_msgs in
prove_obligations

/-- error: an obligation has no proof: Obligation.borrowersAreMembers.borrowUnchecked -/
#guard_msgs in
#check_model

theorem uncheckedTerminalBreaks : ¬ Obligation.borrowersAreMembers.borrowUnchecked := by
  intro kept
  have broken := kept ⟨"atlas"⟩ ⟨"eve"⟩ World.initial _ (by decide) rfl
  exact absurd broken (by decide)

theorem someReachableStateHasAStranger :
    ∃ s, Reachable s ∧ Subject.borrowersAreMembers s = false :=
  ⟨_, .borrowUnchecked ⟨"atlas"⟩ ⟨"eve"⟩ World.initial _ .initial rfl, by decide⟩

/-- error: an obligation has no proof: Obligation.borrowersAreMembers.borrowUnchecked -/
#guard_msgs in
#check_model
