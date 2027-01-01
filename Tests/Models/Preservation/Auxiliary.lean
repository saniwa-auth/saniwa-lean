import Saniwa.Syntax

identifier BookId

identifier MemberId

union Copy
  Shelved
  Borrowed(MemberId)

state
  members : Set MemberId = {}
  shelf : Map BookId Copy = {}
  lastReader : Map BookId MemberId = {}

choices visitors : Set MemberId
  {"ann", "bob"}

choices books : Set BookId
  {"atlas"}

action join
  "A visitor becomes a member"
  pick member in visitors
  members += member

action checkOut
  "A member borrows a book"
  pick book in books
  pick member in members
  shelf[book] := Borrowed(member)

transition giveBack (book : BookId)
  match shelf[book]
    Borrowed member => shelf[book] := Shelved
      lastReader[book] := member
    Shelved => disabled

action checkIn
  "A member returns a book"
  pick book in keys(shelf)
  run giveBack(book)

invariant lastReadersAreMembers [preservation/library]
  for all book in keys(lastReader) : lastReader[book] in members

invariant borrowersAreMembers [preservation/library]
  for all book in keys(shelf) : not (shelf[book] is Borrowed(member) where member not in members)

basis preservation/library
  "The library keeps its records consistent"
  decision preservation/design/library
