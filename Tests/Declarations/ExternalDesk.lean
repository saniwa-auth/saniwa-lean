import Saniwa.Lemmas
import Tests.Support
import Tests.Declarations.ExternalIds

#guard_msgs in
load_model "../Models/Externals/Desk.lean"

open Saniwa.Model Subject

private instance cardReader : readCard.External :=
  ⟨fun card =>
    if card = ⟨"c-ann"⟩ then .ok { reader := ⟨"ann"⟩, number := card }
    else if card = ⟨"c-old"⟩ then .error .Expired
    else .error .Unreadable⟩

private instance stamping : stampOf.External := ⟨fun card => ⟨"stamp of " ++ card.value⟩⟩

private instance cardOffice : newCard.External := ⟨fun reader => .ok ⟨"c-" ++ reader.value⟩⟩

private instance shelf : earlierCards.External := ⟨fun _ => .ofList [⟨"c-old"⟩]⟩

private instance drawer : previousCard.External := ⟨fun _ => some ⟨"c-lost"⟩⟩

private def ann : ReaderId := ⟨"ann"⟩
private def bob : ReaderId := ⟨"bob"⟩
private def annCard : CardNumber := ⟨"c-ann"⟩
private def noHistory : History := { Entered := .ofList [] }

#guard matchesCard ann annCard
#guard !matchesCard bob annCard
#guard !matchesCard ann ⟨"c-old"⟩
#guard admitsCard ann annCard
#guard complaint annCard == 0
#guard complaint ⟨"c-none"⟩ == 1
#guard complaint ⟨"c-old"⟩ == 2
#guard (checkedStamp annCard ⟨"stamp of c-ann"⟩).toOption == some ⟨"stamp of c-ann"⟩
#guard checkedStamp annCard ⟨"forged"⟩ matches .error .Rejected
#guard stampedFor ann annCard ⟨"stamp of c-ann"⟩
#guard !stampedFor bob annCard ⟨"stamp of c-ann"⟩
#guard borrowedBefore ann ⟨"c-old"⟩
#guard borrowedBefore ann ⟨"c-lost"⟩
#guard !borrowedBefore ann annCard
#guard (enter ann annCard).toOption.map readerOf == some ann
#guard enter bob annCard matches .error .Rejected
#guard (register ann World.initial).map (·.cards.get! ann) == some annCard
#guard ((walkIn ann annCard World.initial noHistory).map fun (w, _) => w.stamps.get! ann) ==
  some ⟨"stamp of c-ann"⟩
#guard ((walkIn ann annCard World.initial noHistory).map fun (w, h) => enteredReadersVisited w h) ==
  some true
#guard (walkIn bob annCard World.initial noHistory).isNone
#guard (greetAndKeep ann annCard World.initial).map (·.cards.get! ann) == some annCard
#guard ((register ann World.initial).bind fun w =>
  (walkUp ann ann w noHistory).map fun (after, _) => after.visitors) == some (.ofList [ann])

example : [readCard.External] → ReaderId → CardNumber → Bool := @admitsCard
example : [readCard.External] → [stampOf.External] → ReaderId → CardNumber → Stamp → Bool :=
  @stampedFor
example : [stampOf.External] → (card : CardNumber) → (stamp : Stamp) →
    stamp = stampOf.External.run card → Stamp := @stamped
example : [earlierCards.External] → [previousCard.External] → ReaderId → CardNumber → Bool :=
  @borrowedBefore
example : [newCard.External] → ReaderId → World → Option World := @register
example : [readCard.External] → Type := @Entered
example : [readCard.External] → Type := @History
example : [readCard.External] → [stampOf.External] → Entered → World → World := @Entered.apply
example : [readCard.External] → [stampOf.External] → ReaderId → CardNumber → World → History →
    Option (World × History) := @walkIn
example : [readCard.External] → World → History → Bool := @enteredReadersVisited
example : World → Bool := distinctCards

theorem acceptedIsMatched : Claim.«An accepted card belongs to the reader» := by
  intro _ reader card accepted
  simpa [admitsCard] using accepted

theorem unreadableIsRefused : Claim.«A card that cannot be read is not accepted» := by
  intro _ card reader ⟨failure, unread⟩
  simp [admitsCard, matchesCard, unread]

theorem entryWasMatched : Claim.«An entry was made with the card of its reader» := by
  intro _ entry _
  obtain ⟨reader, card, returned⟩ := entry.made
  simp only [enter.raw] at returned
  split at returned
  next accepted =>
    cases same : entry.data
    rw [same] at returned
    cases returned
    simpa [readerOf, Entered.reader, Entered.card, admitsCard, same] using accepted
  · simp at returned

theorem strangerIsRefused : Claim.«A card of another reader does not open the door» := by
  intro _ _ state reader card stranger history
  have refused : enter reader card = .error .Rejected := by
    have unchecked : enter.raw reader card = .error .Rejected := by
      simp [enter.raw, admitsCard, Bool.eq_false_iff.mpr stranger]
    unfold enter
    split <;> simp_all
  simp [walkIn, refused]

/--
info: proved: An accepted card belongs to the reader (acceptedIsMatched, axioms: #[])
---
info: proved: A card that cannot be read is not accepted (unreadableIsRefused, axioms: #[propext])
---
info: proved: An entry was made with the card of its reader (entryWasMatched, axioms: #[propext])
---
info: not proved: A card of another reader is not greeted
---
info: proved: A card of another reader does not open the door (strangerIsRefused, axioms: #[propext, Quot.sound])
-/
#guard_msgs in
#check_claims

private def sharedCard : World := { World.initial with cards := .ofList [(ann, annCard)] }

theorem registrationCanShareACard :
    ∃ (office : newCard.External) (before after : World),
      distinctCards before = true ∧ @register office bob before = some after ∧
        distinctCards after = false :=
  ⟨{ run := fun _ => .ok annCard }, sharedCard, _, by decide, rfl, by decide⟩
