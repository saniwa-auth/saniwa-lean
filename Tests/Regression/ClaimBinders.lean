import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/ClaimBinders.lean"

open Saniwa.Model Subject

example : Claim.«Each binder has its own type» =
    ∀ state : World, state.members.all (fun x => knownMember x) = true →
      state.books.keys.all (fun x => knownBook x) = true := rfl

example : Claim.«A name bound in a test of an option is not quantified again» =
    ∀ state : World, ∀ bookId : BookId,
      (match (state.books.get! bookId).reservedFor with
        | some x => knownMember x
        | none => false) = true →
      state.books.keys.all (fun x => knownBook x) = true := rfl
