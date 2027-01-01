import Saniwa.Load
import Tests.Library

event CopyBound { book : BookId } from bindCopy

rule bindCopy (book : BookId) : CopyBound
  "Records that a copy is bound"
  CopyBound { book : book }
