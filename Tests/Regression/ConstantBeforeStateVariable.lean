import Tests.Support

namespace Saniwa.Model

opaque closingHour : Int

end Saniwa.Model

enum Shelf
  Top
  Bottom

rule isShelf (shelf : Shelf) : Bool
  "Holds for every shelf"
  shelf = shelf

claim "The top shelf is a shelf"
  premise true
  conclusion isShelf(Top)
  proof pending

claim "The closing hour is fixed"
  premise true
  conclusion closingHour = closingHour
  proof pending

/--
error: the claim "The top shelf is a shelf" uses Top as a constant. Declare Top before the claim
-/
#guard_msgs in
state
  Top : Int = 0

/--
error: the claim "The closing hour is fixed" uses closingHour as a constant. Declare closingHour before the claim
-/
#guard_msgs in
state
  closingHour : Int = 0
