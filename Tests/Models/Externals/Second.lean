import Saniwa.Syntax

identifier BookCode

identifier Shelf

external shelfOf (book : BookCode) : Shelf [book/shelf]
  "Finds the shelf of a book"

event Shelved {book : BookCode, shelf : Shelf} from shelve

rule shelve (book : BookCode) : Shelved
  "Puts a book on its shelf"
  Shelved { book : book, shelf : shelfOf(book) }

basis book/shelf
  "Shelves"
  applies library/loan/standing
