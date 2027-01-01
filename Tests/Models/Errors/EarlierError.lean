import Saniwa.Syntax

rule brokenBefore (flag : Bool) : Bool
  "Refers to a name that does not exist"
  other

event CopyShelved { book : BookId } from shelveCopy

rule shelveCopy (book : BookId) : CopyShelved
  "Records that a copy is shelved"
  CopyShelved { book : book }

rule shelvedBook (shelved : CopyShelved) : BookId
  "Reads the book of a shelved copy"
  shelved.book
