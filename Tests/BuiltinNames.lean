import Tests.Support
import Tests.Library

namespace Saniwa.Model

inductive Lifetime where
  | Duration (number : Int)
  | seconds (number : Int)
  | keys (number : Int)
  | put (number : Int)
  | happened (number : Int)
  | Some (number : Int)
  deriving DecidableEq, Inhabited

inductive Marker where
  | keys
  deriving DecidableEq, Inhabited

end Saniwa.Model

open Saniwa.Model

load_model "Models/BuiltinNames/Cases.lean"

#guard Subject.timed 1 == Lifetime.Duration 1
#guard Subject.counted 1 == Lifetime.seconds 1
#guard Subject.keyed 1 == Lifetime.keys 1
#guard Subject.placed 1 == Lifetime.put 1
#guard Subject.occurred 1 == Lifetime.happened 1
#guard Subject.present 1 == Lifetime.Some 1
#guard Subject.wrapped 1 == some (Lifetime.Duration 1)
#guard Subject.later 0 == 601

example : World → Bool := Subject.occurredAtClock

namespace Saniwa.Model

opaque keys : Int → Int
opaque put : Int → Int
opaque seconds : Int → Int
opaque happened : Int → Int
opaque Some : Int → Int

end Saniwa.Model

/--
error: keys is the name of a provided definition, but the vocabulary also has a function named keys. Rename the function in the vocabulary
---
error: put is the name of a provided definition, but the vocabulary also has a function named put. Rename the function in the vocabulary
---
error: seconds is the name of a provided definition, but the vocabulary also has a function named seconds. Rename the function in the vocabulary
---
error: Some is the name of a provided definition, but the vocabulary also has a function named Some. Rename the function in the vocabulary
---
error: happened is the name of a provided definition, but the vocabulary also has a function named happened. Rename the function in the vocabulary
---
error: case keys of Marker carries no value, so write keys without "(...)"
-/
#guard_msgs in
isolated load_model "Models/BuiltinNames/Functions.lean"

load_model "Models/BuiltinNames/Option.lean"

#guard Subject.optional 1 == some 1
