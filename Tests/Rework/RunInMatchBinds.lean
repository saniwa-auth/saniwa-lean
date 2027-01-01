import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

transition shelveCopy (bookId : BookId)
  let book = books[bookId]
  books[bookId] := book with state : OnShelf

transition restock (bookId : BookId) (copy : Book)
  let kept = copy
  books[bookId] := kept with state : OnShelf

transition shelveIfReserved (bookId : BookId)
  match books[bookId].reservedFor
    Some holder => run shelveCopy(bookId)
    None => disabled

action shelveReservedCopy
  "Runs a transition inside a branch of an action"
  pick bookId in keys(books)
  match books[bookId].reservedFor
    Some holder => run shelveCopy(bookId)
    None => disabled

action shelveThroughTransition
  "Runs a transition that runs another one inside a branch"
  pick bookId in keys(books)
  run shelveIfReserved(bookId)

action shelveLostUnreserved
  "Reads a missing key in a let statement inside a branch"
  pick bookId in lost
  match books[bookId].reservedFor
    Some holder => disabled
    None => run shelveCopy(bookId)

action restockLostUnreserved
  "Passes a map read to a let statement inside a branch"
  pick bookId in lost
  match books[bookId].reservedFor
    Some holder => disabled
    None => run restock(bookId, books[bookId])

open Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

private def world : World :=
  { (default : World) with
    books := .ofList [(b1, { state := .Lent l1, reservedFor := some m1 }),
      (b2, { state := .Lent l2, reservedFor := none })]
    lost := .ofList [b2, absentBook] }

private def onShelf (id : BookId) (after : Option World) : Option Bool :=
  after.map fun w => (w.books.get? id).map (·.state) == some .OnShelf

#guard onShelf b1 (shelveReservedCopy b1 world) == some true
#guard (shelveReservedCopy b2 world).isNone
#guard onShelf b1 (shelveThroughTransition b1 world) == some true
#guard (shelveThroughTransition b2 world).isNone
#guard onShelf b2 (shelveLostUnreserved b2 world) == some true
#guard (shelveLostUnreserved absentBook world).isNone
#guard onShelf absentBook (restockLostUnreserved absentBook world) == some true

#eval expectAgreement program "shelveReservedCopy" shelveReservedCopy
#eval expectAgreement program "shelveThroughTransition" shelveThroughTransition
#eval expectAgreement program "shelveLostUnreserved" shelveLostUnreserved
#eval expectAgreement program "restockLostUnreserved" restockLostUnreserved

#guard exercised program "shelveReservedCopy" shelveReservedCopy
#guard exercised program "shelveThroughTransition" shelveThroughTransition
#guard exercised program "shelveLostUnreserved" shelveLostUnreserved
#guard exercised program "restockLostUnreserved" restockLostUnreserved

#guard_msgs in
#check_action_scopes
