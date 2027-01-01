import Saniwa.Syntax

identifier BookId

identifier MemberId

state
  members : Set MemberId = {}
  loans : Map BookId MemberId = {}

choices books : Set BookId
  {"atlas"}

choices visitors : Set MemberId
  {"eve"}

action join
  "A visitor becomes a member"
  pick member in visitors
  members += member

action borrow
  "A member borrows a book"
  pick book in books
  pick member in members
  loans[book] := member

attacker action borrowUnchecked
  "A terminal records a loan without checking the member"
  pick book in books
  pick member in visitors
  loans[book] := member

invariant borrowersAreMembers [preservation/library]
  for all book in keys(loans) : loans[book] in members

basis preservation/library
  "The library keeps its records consistent"
  decision preservation/design/library
