import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

action shelveLostCopy
  "Shelves a lost copy"
  pick bookId in lost
  let book = books[bookId]
  books[bookId] := book with state : OnShelf

action shelveParenthesized
  "Reads the key inside parentheses"
  pick bookId in lost
  let book = (books[bookId])
  books[bookId] := book with state : OnShelf

action rewriteLostCopy
  "Reads the key outside a let statement"
  pick bookId in lost
  books[bookId] := books[bookId] with state : OnShelf

action keepReservation
  "Reads a field of a missing key in a let statement"
  pick bookId in lost
  let reserved = books[bookId].reservedFor
  books[bookId] := Book { state : OnShelf, reservedFor : reserved }

transition restock (bookId : BookId) (copy : Book)
  let kept = copy
  books[bookId] := kept with state : OnShelf

action restockLost
  "Passes a map read to a let statement of the transition"
  pick bookId in lost
  run restock(bookId, books[bookId])

open Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

private def missing : World := { (default : World) with lost := .ofList [b1] }

private def known : World :=
  { missing with books := .ofList [(b1, { state := .Lent l1, reservedFor := none })] }

#guard (shelveLostCopy b1 known).isSome
#guard (shelveLostCopy b1 missing).isNone
#guard (shelveParenthesized b1 known).isSome
#guard (shelveParenthesized b1 missing).isNone
#guard (rewriteLostCopy b1 missing).map (·.books.get? b1 |>.isSome) == some true
#guard (keepReservation b1 missing).map (·.books.get? b1 |>.isSome) == some true
#guard (restockLost b1 missing).map (·.books.get? b1 |>.isSome) == some true

#eval expectAgreement program "shelveLostCopy" shelveLostCopy
#eval expectAgreement program "shelveParenthesized" shelveParenthesized
#eval expectAgreement program "rewriteLostCopy" rewriteLostCopy
#eval expectAgreement program "keepReservation" keepReservation
#eval expectAgreement program "restockLost" restockLost

#guard exercised program "shelveLostCopy" shelveLostCopy
#guard exercised program "shelveParenthesized" shelveParenthesized

#guard_msgs in
#check_action_scopes
