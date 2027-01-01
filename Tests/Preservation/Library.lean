import Saniwa.Preservation
import Tests.Support
import Tests.Preservation.Ids

#guard_msgs in
load_model "../Models/Preservation/Library.lean"

open Saniwa.Model

theorem unreadableCardLendsNothing : Claim.«A card that cannot be read lends nothing» := by
  intro _ card book state ⟨failure, unread⟩ history
  simp [Subject.borrowByCard, unread]

/-- info: generated 24 obligations and the predicate Reachable -/
#guard_msgs in
#model_obligations

/-- info: proved 24 of 24 obligations -/
#guard_msgs in
prove_obligations

/--
info: proved: A card that cannot be read lends nothing (unreadableCardLendsNothing, axioms: #[propext, Quot.sound])
---
info: not proved: A member who returns a book is the last reader
---
info: every invariant holds in every reachable state: borrowersAreMembers, lastReadersAreMembers, loansWereMadeByMembers, marksMatch (24 obligations, axioms: #[propext, Classical.choice, Quot.sound])
-/
#guard_msgs in
#check_model

example : [markOfBook.External] → [readCard.External] → (s : World) → (history : Subject.History) →
    Reachable s history → Subject.borrowersAreMembers s = true :=
  @Invariant.borrowersAreMembers

example : [markOfBook.External] → [readCard.External] → (s : World) → (history : Subject.History) →
    Reachable s history → Subject.loansWereMadeByMembers s history = true :=
  @Invariant.loansWereMadeByMembers

example : [markOfBook.External] → [readCard.External] → (book : BookId) → (s : World) →
    (history : Subject.History) → (s' : World) → Reachable s history →
    Subject.shelve book s = some s' → Reachable s' history :=
  @Reachable.shelve

#guard_msgs (drop info) in
#check_model

private instance cards : readCard.External :=
  ⟨fun card => if card = ⟨"c-ann"⟩ then .ok ⟨"ann"⟩ else .error .Unreadable⟩

private instance marking : markOfBook.External := ⟨fun book => ⟨"mark of " ++ book.value⟩⟩

private def afterLoan : Option (World × Subject.History) :=
  (Subject.join ⟨"ann"⟩ World.initial).bind fun joined =>
    (Subject.shelve ⟨"atlas"⟩ joined).bind fun stocked =>
      Subject.checkOut ⟨"atlas"⟩ ⟨"c-ann"⟩ stocked { Loaned := .ofList [] }

#guard afterLoan.isSome
#guard (afterLoan.map fun (s, h) => Subject.loansWereMadeByMembers s h) == some true
