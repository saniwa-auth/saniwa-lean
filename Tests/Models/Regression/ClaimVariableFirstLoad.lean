import Saniwa.Syntax

identifier ShelfId

rule isShelf (shelf : ShelfId) : Bool
  "Holds for every shelf"
  shelf = shelf

claim "Every shelf is a shelf"
  premise true
  conclusion isShelf(firstShelf)
  proof pending

claim "Every other shelf is a shelf"
  premise true
  conclusion isShelf(other)
  proof pending
