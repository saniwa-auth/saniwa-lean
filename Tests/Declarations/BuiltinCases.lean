import Saniwa.Load
import Tests.Declarations.Ids

load_model "../Models/Declarations/BuiltinCases.lean"

open Saniwa.Model Subject

#guard some_ 1 == .Some 1
#guard keyed 1 == .keys 1
#guard placed 1 == .put 1
#guard occurred 1 == .happened 1
#guard timed 1 == .Duration 1
#guard counted 1 == .seconds 1
#guard wrapped 1 == some (.Duration 1)
#guard later 0 == 601
#guard unwrapped (.Duration 7) == 7
#guard unwrapped (.Some 8) == 8
#guard usual == .Duration 5
#guard (default : Lifetime) == .Some 0
