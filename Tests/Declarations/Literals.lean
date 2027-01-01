import Saniwa.Load
import Tests.Declarations.Ids

load_model "../Models/Declarations/Literals.lean"

open Saniwa.Model Subject

private def ann : ReaderId := ⟨"ann"⟩
private def bob : ReaderId := ⟨"bob"⟩

#guard turnLimit == 3
#guard longWait.seconds == 600
#guard noWait.seconds == 0
#guard knownReaders == Set.ofList [ann, staff]
#guard noReaders == Set.ofList []
#guard quotas.get? ann == some 2
#guard quotas.get? staff == some 3
#guard quotas.get? bob == none
#guard noQuotas == Map.ofList []
#guard shelves.get! ⟨"A-1"⟩ == Set.ofList [none, some ann]
#guard copies == Set.ofList [.Available, .Borrowed ann]
#guard waits == Set.ofList [⟨1⟩, ⟨600⟩]
#guard candidates == Set.ofList [none, some ann]

#guard World.initial.quota.get? ann == some 2
#guard World.initial.readers == Set.ofList [staff, ann]
#guard World.initial.visitors == Set.ofList []
#guard World.initial.lookup == Map.ofList []
#guard World.initial.turns == 3
#guard World.initial.waiting.seconds == 600
#guard World.initial.current == .Borrowed ann

#guard isKnown bob
#guard !isKnown staff
#guard isStaff staff
#guard !isStaff ann
#guard isNamedStaff staff
#guard hasStaff knownReaders
#guard !hasStaff noReaders
#guard (leave (some ann) World.initial).isSome
#guard (leave (some bob) World.initial).isNone
#guard (leave none World.initial).isNone
