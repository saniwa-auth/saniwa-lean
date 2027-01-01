import Saniwa.Syntax

event Checked { book : BookId } from check

event Wrapped { checked : Option Checked } from wrap

rule check (book : BookId) : Checked
  "Checks a copy"
  Checked { book : book }
