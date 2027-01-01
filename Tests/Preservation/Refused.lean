import Saniwa.Preservation
import Tests.Support
import Tests.Preservation.Ids

#guard_msgs in
load_model "../Models/Preservation/Terminal.lean"

open Saniwa.Model

set_option Elab.async true

/--
error: the obligations are not generated. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
prove_obligations

/-- info: generated 4 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

/--
error: Obligation.borrowersAreMembers.initial is already declared. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
#model_obligations

#guard_msgs (drop error) in
theorem failed : Obligation.borrowersAreMembers.initial := by decide +kernel +revert

/-- error: declaration uses `sorry` -/
#guard_msgs in
theorem skipped : Obligation.borrowersAreMembers.join := by sorry

axiom trusted : Obligation.borrowersAreMembers.borrow

theorem usesTrust : Obligation.borrowersAreMembers.borrow := trusted

theorem extraPremise : ∀ (book : BookId) (member : MemberId) (s s' : World),
    s = World.initial → Subject.borrowersAreMembers s = true →
    Subject.borrowUnchecked book member s = some s' → s = World.initial :=
  fun _ _ _ _ initial _ _ => initial

theorem missingPremise : ∀ (book : BookId) (member : MemberId) (s s' : World),
    Subject.borrowUnchecked book member s = some s' → s = s :=
  fun _ _ _ _ _ => rfl

/--
error: the proof uses sorry: Obligation.borrowersAreMembers.initial (failed)
---
error: the proof uses non-standard axioms: Obligation.borrowersAreMembers.borrow (usesTrust) #[trusted]
---
error: an obligation has no proof: Obligation.borrowersAreMembers.borrowUnchecked
---
error: the proof uses sorry: Obligation.borrowersAreMembers.join (skipped)
-/
#guard_msgs in
#check_model

theorem spelledOut : Subject.borrowersAreMembers World.initial = true := by decide

/--
error: the proof uses non-standard axioms: Obligation.borrowersAreMembers.borrow (usesTrust) #[trusted]
---
error: an obligation has no proof: Obligation.borrowersAreMembers.borrowUnchecked
---
error: the proof uses sorry: Obligation.borrowersAreMembers.join (skipped)
-/
#guard_msgs in
#check_model
