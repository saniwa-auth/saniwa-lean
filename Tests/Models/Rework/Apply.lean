import Saniwa.Syntax
import Tests.Library

event CopyNoted { book : BookId } from noteCopy

rule noteCopy (book : BookId) : CopyNoted
  "Records that a copy is noted"
  CopyNoted { book : book }

history CopyNoted

on CopyNoted (noted)
  lost += noted.book
  unchanged books, loans, clock, members, tickets, refusals, desk

transition handOver (bookId : BookId)
  tickets := tickets
  also(bookId)

action applyDirectly
  "Applies an event in the action"
  pick bookId in keys(books)
  let noted = noteCopy(bookId)
  apply noted

action applyInAdditions
  "Applies an event in the additional updates"
  pick bookId in keys(books)
  let noted = noteCopy(bookId)
  run handOver(bookId) also (handed) {
    apply noted }
