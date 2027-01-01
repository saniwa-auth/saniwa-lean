import Saniwa.Syntax

rule knownMember (member : MemberId) : Bool
  "Reports whether the member is in good standing"
  inGoodStanding(member)

rule knownBook (book : BookId) : Bool
  "Holds for every book"
  book = book

claim "Each binder has its own type"
  premise for all x in members : knownMember(x)
  conclusion for all x in keys(books) : knownBook(x)
  proof pending

claim "A name bound in a test of an option is not quantified again"
  premise books[bookId].reservedFor is Some(x) where knownMember(x)
  conclusion for all x in keys(books) : knownBook(x)
  proof pending
