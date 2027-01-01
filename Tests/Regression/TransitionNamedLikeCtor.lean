import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/TransitionNamedLikeCtor.lean"

open Saniwa.Model Subject

#guard (markLent default ⟨"l1"⟩).state == .Lent ⟨"l1"⟩
#guard ((Lent ⟨"b1"⟩ ⟨"l1"⟩ default).map fun world => (world.books.get! ⟨"b1"⟩).state) ==
  some (.Lent ⟨"l1"⟩)
