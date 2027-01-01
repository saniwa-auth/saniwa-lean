import Saniwa.Syntax

rule mark (member : MemberId) : Bool
  "Reports whether the member is within the limit"
  withinLimit(member)

rule reservedBy (book : Book) : Bool
  "Reports whether the holder is within the limit"
  match book.reservedFor
    Some(rfl) => withinLimit(rfl)
    None => false

rule holderKnown (book : Book) : Bool
  "Reports whether there is a holder within the limit"
  book.reservedFor is Some(none) where withinLimit(none)

rule everyone (members : Set MemberId) : Bool
  "Reports whether every member is within the limit"
  for all rfl in members : withinLimit(rfl)

transition enroll (bookId : BookId)
  match books[bookId].reservedFor
    Some none => members += none
    None => disabled

transition report (bookId : BookId)
  let rfl = books[bookId]
  lost += bookId
  also(bookId)

transition enrollNext (bookId : BookId)
  let some = books[bookId]
  match some.reservedFor
    Some rfl => members += rfl
    None => disabled

action enrollOne
  "Enrolls the holder of a copy"
  pick rfl in keys(books)
  let none = books[rfl]
  run report(rfl) also (some) {
    refusals := refusals }
