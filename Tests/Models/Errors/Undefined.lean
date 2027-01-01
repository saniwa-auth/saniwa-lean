import Saniwa.Syntax

rule retired (book : Book) : Bool
  "Calls a function that does not exist"
  isRetired(book)

rule missingName (flag : Bool) : Bool
  "Reads a name that does not exist"
  flag and other

rule missingType (copy : Copy) : Bool
  "Takes a type that does not exist"
  true

transition discard (bookId : BookId)
  shelves[bookId] := bookId
