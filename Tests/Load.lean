import Saniwa.Load
import Saniwa.Lemmas
import Tests.Library

load_model "Models/Library.lean"

open Saniwa.Model Subject

theorem lentBookNotAvailable : Claim.«A book that is not on the shelf is not available» := by
  intro book lent
  cases state : book.state with
  | OnShelf => simp [isOnShelf, state] at lent
  | Lent loan => exact ⟨.NotAvailable, by simp [available, state]⟩

theorem dueDateAfterLoan : Claim.«A due date is never before the loan» := by
  intro now _
  simp only [dueDate]
  grind

theorem unknownLoanDisabled : Claim.«An unknown loan cannot be returned» := by
  intro state loanId unknown
  unfold giveBack
  cases found : state.loans.get? loanId with
  | none => simp
  | some loan => simp [Map.contains_keys, found] at unknown

/--
info: proved: A book that is not on the shelf is not available (lentBookNotAvailable, axioms: #[propext])
---
info: proved: A due date is never before the loan (dueDateAfterLoan, axioms: #[propext, Classical.choice, Quot.sound])
---
info: proved: An unknown loan cannot be returned (unknownLoanDisabled, axioms: #[propext, Quot.sound])
---
info: not proved: Lending a book that is already lent leaves it unchanged
-/
#guard_msgs in
#check_claims

private def shelved : Book := { state := .OnShelf, reservedFor := none }
private def lentOut : Book := { state := .Lent ⟨"l1"⟩, reservedFor := some ⟨"m1"⟩ }

private def world : World :=
  { (default : World) with
    books := .ofList [(⟨"b1"⟩, lentOut)]
    loans := .ofList [(⟨"l1"⟩, { book := ⟨"b1"⟩, member := ⟨"m1"⟩, dueAt := 7 })] }

#guard !anyFailure true
#guard isOnShelf shelved
#guard !isOnShelf lentOut
#guard (available shelved).toOption == some shelved
#guard available lentOut matches .error .NotAvailable
#guard lendIfFree shelved ⟨"l2"⟩ == { shelved with state := .Lent ⟨"l2"⟩ }
#guard lendIfFree lentOut ⟨"l2"⟩ == lentOut
#guard reservedByOther lentOut ⟨"m2"⟩
#guard !reservedByOther lentOut ⟨"m1"⟩
#guard !reservedByOther shelved ⟨"m1"⟩
#guard ((giveBack ⟨"l1"⟩ world).map fun w => (w.books.get! ⟨"b1"⟩).state) == some .OnShelf
#guard (giveBack ⟨"l2"⟩ world).isNone
#guard oneBookPerLoan world
#guard oneBookPerEvent world ⟨default, default⟩
