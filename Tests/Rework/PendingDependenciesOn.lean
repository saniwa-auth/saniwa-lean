import Saniwa.Syntax
import Tests.Library

event CopySeen { book : BookId, at : Int } from seeCopy

rule seeCopy (book : BookId) (now : Int) : CopySeen
  "Records that a copy is seen"
  CopySeen { book : book, at : now }

history CopySeen

on CopySeen (seen)
  lost += seen.book
  clock := laterTime(seen.at)
  unchanged books, loans, members, tickets, refusals, desk

transition noteCopy (bookId : BookId)
  let seen = seeCopy(bookId, clock)
  apply seen

rule laterTime (now : Int) : Int
  "Computes a later time"
  now + loanPeriod

#guard (Subject.noteCopy ⟨"b1"⟩ default ⟨default⟩).map (·.1.lost.contains ⟨"b1"⟩) == some true
