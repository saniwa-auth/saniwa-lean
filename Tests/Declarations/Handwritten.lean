import Tests.Support
import Tests.Library
import Tests.Declarations.Ids

namespace Saniwa.Model

structure Parchment where value : String

end Saniwa.Model

/--
error: a string is a value of a declared identifier or text type, but this position needs MemberId
---
error: World is already defined. A model has either a handwritten World or one state block
---
error: BookState cannot be used, because it is the name of a provided definition
---
error: World is the state, so it cannot be used as a type here
---
error: Parchment has no Inhabited and DecidableEq instances, so it cannot be used here
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Handwritten.lean"
