import Saniwa.Syntax

actor Desk "Loan desk"

document hold-rules "Hold rules of the town library"
  version "1"
  date "2024-02-29"
  status draft
  url "https://example.org/library/holds"
  keywords "1" "The words MUST and MAY have the meanings of RFC 2119"

requirement hold-rules/hold/lifetime
  "A hold lasts ten minutes"
  section "2"
  level MUST
  subject Desk
  when "A reader places a hold"
  quote "A hold MUST NOT be collected more than ten minutes after it was placed"
  verified yes

basis hold/lifetime
  "A hold expires ten minutes after it was placed"
  applies hold-rules/hold/lifetime

identifier HoldId

record Hold
  placedAt : Int

const holdLifetime : Duration [hold/lifetime]
  Duration(600)

state
  clock : Int = 0
  holds : Map HoldId Hold = {}
  collected : Set HoldId = {}

rule isCurrent (hold : Hold) (now : Int) : Bool [hold/lifetime]
  "Reports whether a hold can still be collected"
  now <= hold.placedAt + holdLifetime

rule isExpired (hold : Hold) (now : Int) : Bool
  "Reports whether a hold has expired"
  now > hold.placedAt + holdLifetime

rule isEarly (hold : Hold) (now : Int) : Bool
  "Reports whether a hold has not reached its last second"
  now < hold.placedAt + seconds(holdLifetime)

rule isLast (hold : Hold) (now : Int) : Bool
  "Reports whether a hold has reached its last second"
  now >= hold.placedAt + holdLifetime

transition place (hold : HoldId)
  require hold not in keys(holds)
  holds[hold] := Hold { placedAt : clock }

transition collect (hold : HoldId)
  require hold in keys(holds)
  require isCurrent(holds[hold], clock)
  collected += hold

action tick
  "One second passes"
  clock := clock + 1

invariant collectedWasPlaced [hold/lifetime]
  for all hold in collected:
    hold in keys(holds)
