import Saniwa.Preservation
import Tests.Support
import Tests.Preservation.Ids

#guard_msgs in
load_model "../Models/Preservation/Auxiliary.lean"

/-- info: generated 8 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

/-- info: proved 8 of 8 obligations -/
#guard_msgs in
prove_obligations

/--
info: every invariant holds in every reachable state: borrowersAreMembers, lastReadersAreMembers (8 obligations, axioms: #[propext, Classical.choice, Quot.sound])
-/
#guard_msgs in
#check_model

open Saniwa.Model

private def strangerBorrowed : World :=
  { World.initial with shelf := .ofList [(⟨"atlas"⟩, .Borrowed ⟨"eve"⟩)] }

theorem lastReadersAloneAreNotPreserved :
    ∃ after, Subject.lastReadersAreMembers strangerBorrowed = true ∧
      Subject.checkIn ⟨"atlas"⟩ strangerBorrowed = some after ∧
        Subject.lastReadersAreMembers after = false :=
  ⟨_, by decide, rfl, by decide⟩
