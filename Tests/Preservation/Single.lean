import Saniwa.Preservation
import Tests.Preservation.Ids

state
  ticks : Int = 0

basis preservation/clock
  "The clock never runs backwards"
  decision preservation/design/library

invariant ticksStayPositive [preservation/clock]
  0 <= ticks

action tick
  "The clock advances"
  ticks := ticks + 1

/-- info: generated 2 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

/-- info: proved 2 of 2 obligations -/
#guard_msgs in
prove_obligations

/--
info: every invariant holds in every reachable state: ticksStayPositive (2 obligations, axioms: #[propext, Classical.choice, Quot.sound])
-/
#guard_msgs in
#check_model

example : ∀ s, Reachable s → Subject.ticksStayPositive s = true := Invariant.ticksStayPositive

example (s : Saniwa.Model.World) (reached : Reachable s) : 0 ≤ s.ticks := by
  simpa [Subject.ticksStayPositive] using Invariant.ticksStayPositive s reached

example (s : Saniwa.Model.World) (reached : Reachable s) : True := by
  induction reached with
  | initial => trivial
  | tick => trivial
