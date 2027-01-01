import Tests.Support

namespace Saniwa.Model

structure World where
  clock : Int
  note : String
  deriving Inhabited

end Saniwa.Model

/--
error: the state field note has a type that is not supported: String
---
error: the state field note has a type that is not supported: String
-/
#guard_msgs in
load_model "../Models/Regression/UnsupportedState.lean"
