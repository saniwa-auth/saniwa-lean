import Saniwa.Syntax

identifier BookId

identifier Genre

identifier MemberId

const founder : MemberId [preservation/library]
  "ann"

state
  genreOf : Map BookId Genre = {"atlas" => "maps"}
  genres : Set Genre = {"maps"}
  members : Set MemberId = {founder}
  loans : Map BookId MemberId = {"atlas" => founder}
  visits : Int = 0

choices books : Set BookId
  {"atlas", "novel"}

choices subjects : Set Genre
  {"maps", "fiction"}

choices visitors : Set MemberId
  {"eve"}

transition catalogue (book : BookId) (genre : Genre)
  require not book in keys(genreOf)
  genreOf[book] := genre
  genres += genre

transition lend (book : BookId) (member : MemberId)
  require member in members
  loans[book] := member

transition admit (member : MemberId)
  members += member
  visits := visits + 1

action add
  "The library adds a book"
  pick book in books
  pick genre in subjects
  run catalogue(book, genre)

action join
  "A visitor becomes a member"
  pick member in visitors
  run admit(member)

action borrow
  "A member borrows a book"
  pick book in books
  pick member in members
  run lend(book, member)

invariant borrowersAreMembers [preservation/library]
  for all book in keys(loans) : loans[book] in members

invariant everyGenreHasABook [preservation/library]
  for all genre in genres : for some book in keys(genreOf) : genreOf[book] = genre

invariant founderStays [preservation/library]
  founder in members and 0 <= visits

basis preservation/library
  "The library keeps its records consistent"
  decision preservation/design/library
