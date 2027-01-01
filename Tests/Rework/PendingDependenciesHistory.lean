import Saniwa.Syntax
import Tests.Library

event CopyTaken { book : BookId } from takeBook

event CopyGone { book : BookId } from dropBook

rule takeBook (book : BookId) : CopyTaken
  "Records that a copy is taken"
  CopyTaken { book : book }

history CopyTaken, CopyGone

on CopyTaken (taken)
  lost += taken.book
  unchanged books, loans, clock, members, tickets, refusals, desk

invariant takenOnce [take/once]
  for all first in happened(CopyTaken), second in happened(CopyTaken):
    first.book = second.book implies first = second

transition takeAway (bookId : BookId)
  let taken = takeBook(bookId)
  apply taken

rule dropBook (book : BookId) : CopyGone
  "Records that a copy is gone"
  CopyGone { book : book }

basis take/once
  "A copy is taken once"
  decision library/design/one-loan-per-book

#guard Subject.takenOnce default ⟨default, default⟩
#guard (Subject.takeAway ⟨"b1"⟩ default ⟨default, default⟩).map (·.1.lost.contains ⟨"b1"⟩) ==
  some true
