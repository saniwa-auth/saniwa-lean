import Tests.Support
import Tests.Library

/--
error: the rule typoRule, which creates Noted, is missing or has an error
---
error: the rule fileBook, which creates Filed, is missing or has an error
-/
#guard_msgs in
isolated load_model "../Models/Regression/MissingMaker.lean"

event Lost { book : BookId } from notYetWritten

/--
error: the intermediate representation cannot be written, because the rule notYetWritten, which creates Lost, is missing or has an error
-/
#guard_msgs in
show_ir

rule notYetWritten (book : BookId) : Lost
  "Records that a copy is lost"
  Lost { book : book }

/--
error: the intermediate representation cannot express these declarations: notYetWritten
-/
#guard_msgs in
show_ir
