import Saniwa.Syntax

rule matching (card : Stamped) (book : Shelved) : Bool
  "Compares the records of two modules with the functions that made them"
  card.stamp = stampOf(card.card) and book.shelf = shelfOf(book.book)
