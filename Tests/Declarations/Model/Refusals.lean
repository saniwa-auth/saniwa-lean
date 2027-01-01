import Tests.Support
import Tests.Declarations.Model.Frontend

/--
error: isOpen appears twice in group desk
---
error: the model cannot be written, because an earlier part of the file has an error
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Group.lean"

/-- error: the model cannot be written, because an earlier part of the file has an error -/
#guard_msgs in
isolated show_model_dropping [load_model "../../Models/Declarations/Model/Nowhere.lean"]

/-- error: the model cannot be written, because an earlier part of the file has an error -/
#guard_msgs in
isolated show_model_dropping [
  load_model "../../Models/Declarations/Model/Nowhere.lean",
  load_model "../../Models/Declarations/Model/Keys.lean"]

/--
error: line 8: unexpected identifier; expected saniwaDecl
---
error: line 11: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Statement.lean"

/--
error: line 7: unexpected identifier; expected saniwaDecl
---
error: line 11: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Heading.lean"

/--
error: line 7: unexpected identifier; expected saniwaDecl
---
error: line 15: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Between.lean"

/--
error: line 3: unexpected identifier; expected saniwaDecl
---
error: line 11: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Leading.lean"

/--
error: line 3: unexpected identifier; expected saniwaDecl
---
error: line 7: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Only.lean"

/--
error: line 7: unexpected token '#saniwa_model'; expected sx
---
error: line 9: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Unfinished.lean"

/--
error: line 7: unexpected token ':='; expected identifier
---
error: line 9: the model cannot be written, because the file has a syntax error above this command
---
info: nothing is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Command.lean"

/--
error: line 87: unexpected identifier; expected saniwaDecl
---
info: a model is written
-/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Valid.lean"

/-- info: a model is written -/
#guard_msgs in
run_file "../../Models/Declarations/Model/Source/Guarded.lean"
