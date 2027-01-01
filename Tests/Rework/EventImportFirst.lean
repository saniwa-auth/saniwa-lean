import Saniwa.Load
import Tests.Library

event CopyWeeded { book : BookId } from weedCopy

rule weedCopy (book : BookId) : CopyWeeded
  "Records that a copy is weeded"
  CopyWeeded { book : book }
