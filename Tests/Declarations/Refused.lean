import Tests.Support
import Tests.Declarations.Ids

/--
error: the intermediate representation cannot express these declarations: inSet, inMap, below, clear, bounded
-/
#guard_msgs in
show_ir_after "../Models/Declarations/Refused.lean"
