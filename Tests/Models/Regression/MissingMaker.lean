import Saniwa.Syntax

event Noted { book : BookId } from typoRule

event Filed { book : BookId } from fileBook

rule okBook (book : BookId) : Bool
  "Holds for every book"
  book = book

transition fileBook (bookId : BookId)
  lost += bookId
