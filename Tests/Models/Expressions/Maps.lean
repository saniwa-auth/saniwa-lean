import Saniwa.Syntax

rule dueTable (first : MemberId) (second : MemberId) : Map MemberId Int
  "Builds a table of due times"
  {first => 1, second => 2}

rule emptyTable (member : MemberId) : Map MemberId Int
  "Builds an empty table"
  {}

rule emptyMembers (member : MemberId) : Set MemberId
  "Builds an empty set"
  {}

rule dueOf (member : MemberId) (early : Bool) : Map MemberId Int
  "Writes into a table that is written in place"
  put({member => 1}, member, if early [maps/due] then 2 else 3)

transition clearBooks
  books := {}

action clear
  "The catalogue is cleared"
  run clearBooks()

invariant noBooks [maps/due]
  books = {}

basis maps/due
  "A loan has a due date"
  applies library/loan/due
