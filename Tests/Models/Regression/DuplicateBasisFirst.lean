import Saniwa.Syntax

rule okBook (book : Book) : Bool [twice/shelf]
  "Reports whether the book is on the shelf"
  book.state = OnShelf

basis twice/shelf
  "The first title"
  applies library/loan/shelf
