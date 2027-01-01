import Saniwa.Preservation
import Tests.Support
import Tests.Preservation.Ids

#guard_msgs in
load_model "../Models/Preservation/Loans.lean"

/-- info: generated 24 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

/-- info: proved 24 of 24 obligations -/
#guard_msgs in
prove_obligations

/--
info: every invariant holds in every reachable state: clockNeverNegative, dueAfterStart, eventsAreRecorded, lentBooksPointAtALoan, oneBookPerEvent, refusedBooksWereReserved (24 obligations, axioms: #[propext, Classical.choice, Quot.sound])
-/
#guard_msgs in
#check_model

open Saniwa.Model

private instance numbering : loanIdOf.External := ⟨fun ticket => ⟨"loan " ++ ticket.value⟩⟩

private instance generous : withinLimit.External := ⟨fun _ => true⟩

private def borrowed : Option (World × Subject.History) :=
  Subject.borrow ⟨"atlas"⟩ ⟨"ann"⟩ ⟨"t1"⟩ World.initial
    { BookLent := .ofList [], LendRefused := .ofList [] }

#guard (borrowed.map fun (s, _) => s.loans.get? ⟨"loan t1"⟩).join.isSome
#guard (borrowed.bind fun (s, _) => Subject.bringBack ⟨"loan t1"⟩ s).isSome
