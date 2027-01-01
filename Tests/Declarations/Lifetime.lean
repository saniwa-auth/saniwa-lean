import Saniwa.Load

load_model "../Models/Declarations/Lifetime.lean"

open Saniwa.Model Subject

private def hold : HoldId := ⟨"h1"⟩
private def placed : Hold := { placedAt := 100 }

#guard holdLifetime.seconds == 600
#guard isCurrent placed 699
#guard isCurrent placed 700
#guard !isCurrent placed 701
#guard !isExpired placed 700
#guard isExpired placed 701
#guard isEarly placed 699
#guard !isEarly placed 700
#guard !isLast placed 699
#guard isLast placed 700

#guard World.initial.clock == 0
#guard World.initial.holds == Map.ofList []
#guard World.initial.collected == Set.ofList []
#guard ((tick World.initial).map (·.clock)) == some 1

private def waiting (clock : Int) : World :=
  { World.initial with clock, holds := .ofList [(hold, placed)] }

#guard ((place hold { World.initial with clock := 100 }).map (·.holds.get! hold)) == some placed
#guard (place hold (waiting 100)).isNone
#guard ((collect hold (waiting 700)).map (·.collected.contains hold)) == some true
#guard (collect hold (waiting 701)).isNone
#guard collectedWasPlaced World.initial
