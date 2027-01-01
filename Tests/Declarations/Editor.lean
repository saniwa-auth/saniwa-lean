import Tests.Declarations.Directly
import Tests.Declarations.Ids

/--
info: declarations: 57 directly, 57 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/Catalogue.lean"

/--
info: declarations: 10 directly, 10 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/Lending.lean"

/--
info: declarations: 8 directly, 8 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/Names.lean"

/--
info: declarations: 11 directly, 11 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/Values.lean"

/--
info: declarations: 15 directly, 15 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/Lifetime.lean"

/--
info: declarations: 21 directly, 21 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/Literals.lean"

/--
info: declarations: 11 directly, 11 loaded
-/
#guard_msgs in
check_directly "../Models/Declarations/BuiltinCases.lean"

/--
error: the intermediate representation cannot be written, because these declarations are still waiting: forget, isHere, isOpen
---
error: undefined state variable: readers
---
error: undefined type: Vanished
---
error: undefined name: missing
-/
#guard_msgs in
errors_directly "
transition forget
  readers := readers

rule isHere (place : Vanished) : Bool
  \"Uses a type that does not exist\"
  true

rule isOpen (flag : Bool) : Bool
  \"Uses a name that does not exist\"
  flag = missing

#saniwa_ir \"unused.json\"
"
