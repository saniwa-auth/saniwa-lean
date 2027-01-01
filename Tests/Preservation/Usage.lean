import Saniwa.Preservation

#guard_msgs in
load_model "../Models/Preservation/Usage.lean"

/-- info: generated 2 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

theorem startsPositive : Obligation.ticksStayPositive.initial := by
  simp only [Obligation.ticksStayPositive.initial]
  decide

theorem unfoldedBySimp : Obligation.ticksStayPositive.tick := by
  simp only [Obligation.ticksStayPositive.tick]
  saniwa_preserve

theorem unfoldedByName : Obligation.ticksStayPositive.tick := by
  unfold Obligation.ticksStayPositive.tick
  saniwa_preserve

example : Obligation.ticksStayPositive.tick := by
  simp [Obligation.ticksStayPositive.tick]
  saniwa_preserve

example (s : Saniwa.Model.World) (reached : Reachable s) : True := by
  cases reached <;> trivial

/-- info: proved 0 of 2 obligations, 2 had a proof -/
#guard_msgs in
prove_obligations

/--
info: every invariant holds in every reachable state: ticksStayPositive (2 obligations, axioms: #[propext, Classical.choice, Quot.sound])
-/
#guard_msgs in
#check_model

example (s : Saniwa.Model.World) (reached : Reachable s) :
    Subject.ticksStayPositive s = true := by
  simp only [Invariant.ticksStayPositive s reached]
