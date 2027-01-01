import Saniwa.Syntax
import Tests.Library

transition shelveCopy (bookId : BookId)
  books[bookId] := books[bookId] with state : OnShelf

transition reportCopy (bookId : BookId)
  lost += bookId
  also(bookId)

transition relayReport (bookId : BookId)
  also(bookId)
  run shelveCopy(bookId)

action reportThenShelve
  "Runs a transition inside the additional updates"
  pick bookId in keys(books)
  run reportCopy(bookId) also (reported) {
    run shelveCopy(reported) }
