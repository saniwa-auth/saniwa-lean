import Tests.Declarations.ExternalFirst
import Tests.Declarations.ExternalSecond

load_model "../Models/Externals/Both.lean"

open Saniwa.Model Subject

private instance plainStamps : stampOf.External := ⟨fun card => ⟨card.value⟩⟩

private instance plainShelves : shelfOf.External := ⟨fun book => ⟨book.value⟩⟩

#guard matching (stampCard ⟨"c1"⟩) (shelve ⟨"b1"⟩)

example : [shelfOf.External] → [stampOf.External] → Stamped → Shelved → Bool := @matching
