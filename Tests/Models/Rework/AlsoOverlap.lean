import Saniwa.Syntax
import Tests.Library

transition reportCopy (bookId : BookId)
  lost += bookId
  also(bookId)

action reportTwice
  "Writes the same state variable again in a branch of the additional updates"
  pick bookId in keys(books)
  pick member in members
  run reportCopy(bookId) also (reported) {
    match books[reported].reservedFor
      Some holder => lost += reported
      None => members += member }
