import Saniwa.Syntax

union Seat
  Taken(

state
  seats : Set = {}

rule useSeat (seat : Seat) : Bool
  "Uses a broken type"
  true

transition touch
  seats := seats
