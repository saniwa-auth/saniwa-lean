import Saniwa.Load
import Tests.Declarations.ExternalIds

rule sameShelf (book : BookCode) (shelf : Shelf) : Bool
  "Reports whether the book belongs on the shelf"
  shelfOf(book) = shelf

identifier BookCode

identifier Shelf

external shelfOf (book : BookCode) : Shelf [book/shelf]
  "Finds the shelf of a book"

basis book/shelf
  "Shelves"
  applies library/loan/standing

open Saniwa.Model Subject

private instance plainShelves : shelfOf.External := ⟨fun book => ⟨book.value⟩⟩

#guard sameShelf ⟨"b1"⟩ ⟨"b1"⟩
#guard !sameShelf ⟨"b1"⟩ ⟨"b2"⟩

example : [shelfOf.External] → BookCode → Shelf → Bool := @sameShelf
