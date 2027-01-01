import Saniwa.Syntax
import Tests.Library

event CopyChecked { book : BookId } from checkCopy

rule checkCopy (book : BookId) (allowed : Bool) : CopyChecked or LendError records CopyChecked
  "Records the same event on success and on refusal"
  require allowed
    else Reserved [same/rule] record CopyChecked { book : book }
  ok CopyChecked { book : book }

basis same/rule
  "Only an allowed check succeeds"
  applies library/loan/shelf
