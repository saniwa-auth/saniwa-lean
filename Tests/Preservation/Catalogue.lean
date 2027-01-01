import Saniwa.Preservation
import Tests.Support
import Tests.Preservation.Ids

#guard_msgs in
load_model "../Models/Preservation/Catalogue.lean"

open Saniwa.Model

/-- info: generated 12 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

/--
info: proved 11 of 12 obligations
not proved:
  Obligation.everyGenreHasABook.add
-/
#guard_msgs in
prove_obligations

/-- error: an obligation has no proof: Obligation.everyGenreHasABook.add -/
#guard_msgs in
#check_model

theorem addKeepsGenresCovered : Obligation.everyGenreHasABook.add := by
  intro book genre s s' _ covered _ step
  simp only [Subject.add, Subject.catalogue] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i fresh
  cases step
  simp only [Subject.everyGenreHasABook, Set.all_eq_true, Set.any_eq_true, decide_eq_true_eq]
    at covered ⊢
  intro other listed
  rw [Set.contains_insert, Bool.or_eq_true, beq_iff_eq] at listed
  rcases listed with rfl | listed
  · exact ⟨book, by simp, by simp⟩
  · obtain ⟨witness, known, same⟩ := covered other listed
    have different : witness ≠ book := by
      rintro rfl
      simp [known] at fresh
    rw [Map.contains_keys] at known
    exact ⟨witness, by simpa [different] using known, by simp [different, same]⟩

/--
info: every invariant holds in every reachable state: borrowersAreMembers, everyGenreHasABook, founderStays (12 obligations, axioms: #[propext, Classical.choice, Quot.sound])
-/
#guard_msgs in
#check_model

/-- info: proved 0 of 12 obligations, 12 had a proof -/
#guard_msgs in
prove_obligations

example : ∀ s, Reachable s → Subject.everyGenreHasABook s = true :=
  Invariant.everyGenreHasABook
