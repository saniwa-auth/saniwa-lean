import Saniwa.Load
import Tests.Declarations.Ids

rule canBorrow (seat : Seat) : Bool
  "Reports whether the seat is free"
  match seat
    Free => true
    Taken(_) => false

rule seatOf (reader : ReaderId) : Seat or SeatError
  "Returns the seat of a reader"
  require not reader = closedReader
    else Closed [catalogue/direct]
  ok (Taken(reader))

rule anyClosed (listed_ : Set ReaderId) : Bool
  "Reports whether the closed reader is listed"
  (for some item in listed_: item = closedReader) and closedReader in listed_

rule takenByClosed (seat : Seat) : Bool
  "Reports whether the closed reader has the seat"
  seat is Taken(occupant) where occupant = closedReader or seat = Free

rule canSit (reader : ReaderId) : Bool
  "Reads both cases of a result"
  match seatOf(reader)
    ok(found) => found = Taken(closedReader)
    error(reason) => reason = Closed and reader = closedReader

transition take (reader : ReaderId) (number : SeatId)
  let current = seats[number]
  require canBorrow(current)
  match seatOf(reader)
    ok seat =>
      seats[number] := seat
      also(reader)
    Closed => disabled

action sit
  "A reader takes a seat"
  pick reader in readers
  pick number in keys(seats)
  run take(reader, number) also (seated) {
    seated_readers += seated
      when not seated = closedReader }

attacker action intrude
  "An attacker takes a seat"
  pick number in keys(seats)
  run take(closedReader, number) also (seated) {
    seated_readers += seated }

invariant seatedAreReaders [catalogue/direct]
  for all reader in seated_readers:
    reader in readers and or_not

const or_not : Bool [catalogue/direct]
  true

claim "A free seat is not taken"
  premise canBorrow(seat)
  conclusion not seat = Taken(closedReader)
  proof pending

claim "The closed reader gets no seat"
  premise reader = closedReader
  conclusion seatOf(reader) is error
  proof pending

claim "Some listed reader is the closed reader"
  premise anyClosed(listed_)
  conclusion for some item in listed_: item = closedReader
  proof pending

claim "A missing seat cannot be taken"
  premise number not in seats
  conclusion take(reader, number) is disabled
  proof pending

group everyone = readers, seated_readers

state
  seats : Map SeatId Seat = {}
  readers : Set ReaderId = {}
  seated_readers : Set ReaderId = {}

const closedReader : ReaderId [catalogue/direct]
  "closed"

enum SeatError
  Closed

union Seat
  Free
  Taken(ReaderId)

identifier ReaderId

identifier SeatId

basis catalogue/direct
  "Seats are taken one at a time"
  decision catalogue/design/lending

/--
info: not proved: A free seat is not taken
---
info: not proved: The closed reader gets no seat
---
info: not proved: Some listed reader is the closed reader
---
info: not proved: A missing seat cannot be taken
-/
#guard_msgs in
#check_claims

open Saniwa.Model Subject

private def reader : ReaderId := ⟨"r1"⟩
private def number : SeatId := ⟨"s1"⟩

private def room : World :=
  { World.initial with seats := .ofList [(number, .Free)], readers := .ofList [reader] }

#guard ((sit reader number room).map fun w => w.seats.get! number) == some (.Taken reader)
#guard ((sit reader number room).map fun w => w.seated_readers.contains reader) == some true
#guard ((intrude number room).map (·.seats.get! number)) == none
#guard seatedAreReaders room
#guard anyClosed (.ofList [closedReader])
#guard !anyClosed (.ofList [reader])
#guard takenByClosed (.Taken closedReader)
#guard !takenByClosed (.Taken reader)
#guard !canSit reader
#guard canSit closedReader
#guard canBorrow .Free
#guard closedReader == ⟨"closed"⟩
