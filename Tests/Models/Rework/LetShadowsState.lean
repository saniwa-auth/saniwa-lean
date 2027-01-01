import Saniwa.Syntax
import Tests.Library

event CopyFiled { book : BookId } from fileCopy

rule fileCopy (book : BookId) : CopyFiled
  "Records that a copy is filed"
  CopyFiled { book : book }

history CopyFiled

on CopyFiled (refusals)
  lost += refusals.book
  unchanged books, loans, clock, members, tickets, refusals, desk

transition shadowByLet (bookId : BookId)
  let books = books[bookId]
  lost += bookId

transition shadowByParameter (loans : BookId)
  lost += loans

transition shadowByBinder (bookId : BookId)
  match books[bookId].reservedFor
    Some clock => members += clock
    None => disabled

transition shadowByIsSome (bookId : BookId)
  require books[bookId].reservedFor is Some(members) where members = members
  lost += bookId

transition handBack (bookId : BookId)
  tickets := tickets
  also(bookId)

action shadowByPick
  "Names a picked value like a state variable"
  pick tickets in keys(books)
  lost += tickets

action shadowByActionLet
  "Names a let statement like a state variable"
  pick bookId in keys(books)
  let lost = books[bookId]
  books[bookId] := lost

action shadowByActionBinder
  "Names a binder of the action like a state variable"
  pick bookId in keys(books)
  match books[bookId].reservedFor
    Some desk => members += desk
    None => disabled

action shadowByAdditions
  "Names the value of the additional updates like a state variable"
  pick bookId in keys(books)
  run handBack(bookId) also (refusals) {
    lost += refusals }

invariant shadowByRange [shadow/invariant]
  for all books in members:
    books in members

basis shadow/invariant
  "A member is a member"
  decision library/design/one-loan-per-book
