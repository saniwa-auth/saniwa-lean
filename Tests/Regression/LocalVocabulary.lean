import Tests.Support
import Saniwa.State

namespace Saniwa.Model

structure BookId where value : String deriving DecidableEq, Inhabited

inductive Err where
  | Plain
  | Blocked (until_ : Int)
  deriving DecidableEq, Inhabited

structure Span where
  «from» : Int
  deriving DecidableEq, Inhabited

structure World where
  noted : Set BookId
  clock : Int
  deriving Inhabited

end Saniwa.Model

register_requirement_ids library/loan/shelf

#guard_msgs in
load_model "../Models/Regression/LocalVocabulary.lean"

open Saniwa.Model Subject

private def copy : BookId := ⟨"b1"⟩

#guard mk 3 == .Blocked 3
#guard (shift ⟨1⟩ 5).from == 5
#guard (note copy true default).map (·.noted.contains copy) == some true
#guard (note copy false default).map (·.noted.contains copy) == some true

theorem refusalIsError : Claim.«A refused search is an error» := fun _ _ =>
  Or.inr ⟨_, _, rfl⟩

theorem allowedIsNotError : Claim.«An allowed search is not an error» := fun _ _ refused =>
  refused.elim (fun ⟨_, failed⟩ => nomatch failed) (fun ⟨_, _, recorded⟩ => nomatch recorded)

/--
info: proved: A refused search is an error (refusalIsError, axioms: #[])
---
info: proved: An allowed search is not an error (allowedIsNotError, axioms: #[])
-/
#guard_msgs in
#check_claims
