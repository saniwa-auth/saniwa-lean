import Saniwa.Syntax
import Tests.Library

transition reportTwiceOnOnePath (bookId : BookId)
  also(bookId)
  lost += bookId
  also(bookId)

transition reportBeforeMatch (bookId : BookId)
  also(bookId)
  match books[bookId].reservedFor
    Some holder => also(bookId)
    None => disabled

transition reportDifferentTypes (bookId : BookId) (member : MemberId)
  match books[bookId].reservedFor
    Some holder => also(bookId)
    None => also(member)
