import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/NamesLikeConstructors.lean"

open Saniwa.Model Subject

private def copy : BookId := ⟨"b1"⟩

private def reserved : World :=
  { (default : World) with
    books := .ofList [(copy, { state := .OnShelf, reservedFor := some ⟨"m1"⟩ })] }

#guard (enroll copy reserved).map (·.members.contains ⟨"m1"⟩) == some true
#guard (enroll copy default).isNone
#guard (enrollNext copy reserved).map (·.members.contains ⟨"m1"⟩) == some true
#guard (enrollOne copy reserved).map (·.lost.contains copy) == some true
#guard (enrollOne copy default).isNone
