import Tests.Vocabulary

namespace Saniwa.Model

structure ShelfMark where
  shelf : Int
  deriving DecidableEq, Inhabited

inductive MarkError where
  | Unreadable
  | Foreign (mark : ShelfMark)
  deriving DecidableEq, Inhabited

def parseMarkImpl (ticket : Ticket) : Except MarkError BookId :=
  if ticket.value = "t1" then .ok ⟨"b1"⟩
  else if ticket.value = "t9" then .error .Unreadable
  else .error (.Foreign ⟨7⟩)

@[implemented_by parseMarkImpl] opaque parseMark : Ticket → Except MarkError BookId

def scanShelfImpl (ticket : Ticket) : Except ShelfMark BookId :=
  if ticket.value = "t1" then .ok ⟨"b2"⟩ else .error ⟨4⟩

@[implemented_by scanShelfImpl] opaque scanShelf : Ticket → Except ShelfMark BookId

inductive ClashingError where
  | error
  | Other
  deriving DecidableEq, Inhabited

opaque checkClashing : Ticket → Except ClashingError BookId

end Saniwa.Model
