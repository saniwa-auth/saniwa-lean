import Tests.Support
import Tests.Declarations.Ids

/-- error: the intermediate representation cannot express these declarations: isStaff, isGuest, isDesk, leave, visit, staffKnown -/
#guard_msgs in
show_ir_after "../Models/Declarations/Values.lean"
