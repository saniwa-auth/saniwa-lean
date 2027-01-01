import Saniwa.Load
import Tests.Declarations.Ids

rule isKnown (reader : ReaderId) : Bool
  "Compares a reader with itself"
  reader = reader

identifier ReaderId

claim "Every reader is known"
  premise true
  conclusion isKnown(spare)
  proof pending

/--
error: the claim "Every reader is known" uses spare as one of its variables. Declare spare before the claim
-/
#guard_msgs in
const spare : ReaderId [catalogue/direct]
  "spare"

/--
error: the claim "Every reader is known" uses spare as one of its variables. Declare spare before the claim
-/
#guard_msgs in
state
  spare : Set ReaderId = {}

basis catalogue/direct
  "Seats are taken one at a time"
  decision catalogue/design/lending
