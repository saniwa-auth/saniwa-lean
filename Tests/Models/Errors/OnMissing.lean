import Saniwa.Syntax

event BookLost { book : BookId } from loseBook

rule loseBook (book : BookId) : BookLost
  "Records that a book is lost"
  BookLost { book : book }

on BookLost (loss)
  lost += loss.book
  unchanged books, loans, clock, members, desk
