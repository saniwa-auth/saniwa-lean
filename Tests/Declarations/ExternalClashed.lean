import Tests.Support
import Tests.Declarations.ExternalFirst
import Tests.Declarations.ExternalClash

/-- error: the intermediate representation cannot be written, because of a duplicate name: stampOf -/
#guard_msgs in
show_ir
