import Saniwa.Load
import Tests.Declarations.ExternalIds

rule sameShelf (book : BookCode) (shelf : Shelf) : Bool
  "Reports whether the book belongs on the shelf"
  shelfOf(book) = shelf

identifier BookCode

identifier Shelf

external shelfOf (book : BookCode) : Shelf [book/shelf]
  "Finds the shelf of a book"

rule isShelf (shelf : Shelf) : Bool
  "Accepts a shelf"
  shelf = shelf

claim "A variable can have the name of a function declared earlier"
  premise true
  conclusion isShelf(shelfOf)
  proof pending

claim "A variable can have the name of a function declared later"
  premise true
  conclusion isShelf(homeOf)
  proof pending

external homeOf (book : BookCode) : Shelf [book/shelf]
  "Finds the home shelf of a book"

basis book/shelf
  "Shelves"
  applies library/loan/standing

open Saniwa.Model Subject

private instance plainShelves : shelfOf.External := ⟨fun book => ⟨book.value⟩⟩

#guard sameShelf ⟨"b1"⟩ ⟨"b1"⟩
#guard !sameShelf ⟨"b1"⟩ ⟨"b2"⟩

example : [shelfOf.External] → BookCode → Shelf → Bool := @sameShelf

example : Claim.«A variable can have the name of a function declared earlier» =
    ∀ shelfOf : Shelf, true = true → isShelf shelfOf = true := rfl

example : Claim.«A variable can have the name of a function declared later» =
    ∀ homeOf : Shelf, true = true → isShelf homeOf = true := rfl
