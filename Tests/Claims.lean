import Saniwa.Syntax
import Tests.Library

rule flagGiven (flag : Bool) : Bool
  "Returns the flag as it is"
  flag

rule holderAbsent (holder : Option MemberId) : Bool
  "Reports whether there is no holder"
  holder = None

rule onTheShelf (state : BookState) : Bool
  "Reports whether the state is on the shelf"
  state = OnShelf

claim "True is passed as the value true"
  premise true
  conclusion flagGiven(true)
  proof external

claim "False is passed as the value false"
  premise true
  conclusion not flagGiven(false)
  proof external

claim "None is passed as the value None"
  premise true
  conclusion holderAbsent(None)
  proof external

claim "A value of an enumerated type is passed as that value"
  premise true
  conclusion onTheShelf(OnShelf)
  proof external

claim "A closed desk is not open"
  premise desk.isOpen = false
  conclusion not desk.isOpen
  proof external

open Saniwa.Model

theorem trueIsPassed : Claim.«True is passed as the value true» := fun _ => rfl

theorem falseIsPassed : Claim.«False is passed as the value false» := by
  intro _
  simp [Subject.flagGiven]

theorem noneIsPassed : Claim.«None is passed as the value None» := fun _ => rfl

theorem shelfIsPassed : Claim.«A value of an enumerated type is passed as that value» :=
  fun _ => rfl

theorem closedDeskNotOpen : Claim.«A closed desk is not open» := by
  intro _ closed
  simp [closed]

example : Claim.«A closed desk is not open» =
    ∀ state : World, state.desk.isOpen = false → ¬state.desk.isOpen = true := rfl

/--
info: proved: True is passed as the value true (trueIsPassed, axioms: #[])
---
info: proved: False is passed as the value false (falseIsPassed, axioms: #[propext])
---
info: proved: None is passed as the value None (noneIsPassed, axioms: #[])
---
info: proved: A value of an enumerated type is passed as that value (shelfIsPassed, axioms: #[])
---
info: proved: A closed desk is not open (closedDeskNotOpen, axioms: #[propext])
-/
#guard_msgs in
#check_claims
