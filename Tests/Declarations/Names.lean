import Saniwa.Load
import Tests.Declarations.Ids

load_model "../Models/Declarations/Names.lean"

open Saniwa.Model Subject

#guard (default : Tone) == .instInhabitedTone
#guard (default : Names).wellFormed == .instInhabitedTone
#guard World.initial.value == ⟨"a"⟩
#guard World.initial.held.value == ⟨"b"⟩
#guard World.initial.held.wellFormed == .wellFormed
#guard ((shut World.initial).map (·.value)) == some ⟨"b"⟩
