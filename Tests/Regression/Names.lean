import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/EventNamedLikeValue.lean"

open Saniwa.Model Subject

private def shelved : Book := { state := .OnShelf, reservedFor := none }

#guard isOnShelf shelved
#guard (lend shelved ⟨"b1"⟩).toOption.map (·.book) == some ⟨"b1"⟩
