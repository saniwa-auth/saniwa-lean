import Saniwa.Syntax

identifier ReaderId

enum Standing
  Good
  Blocked

union Seat
  Free
  Taken(ReaderId)

record Desk
  seat : Seat
  standing : Standing

duration Duration [catalogue/duration]

const blocked : Standing [catalogue/default]
  Blocked

state
  desks : Map ReaderId Desk = {}
  readers : Set ReaderId = {}

rule isFree (seat : Seat) : Bool
  "Reports whether the seat is free"
  match seat
    Free => true
    Taken(_) => false

transition take (reader : ReaderId)
  require isFree(desks[reader].seat)
  desks[reader] := Desk { seat : Taken(reader), standing : Good }

action sit
  "A reader takes a seat"
  pick reader in readers
  run take(reader)

basis catalogue/duration
  "A duration is counted in seconds"
  decision catalogue/design/format

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
