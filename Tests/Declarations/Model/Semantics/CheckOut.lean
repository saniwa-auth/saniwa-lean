import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

#guard (transitions.filter (·.1 == "checkOut")).length == 1

#eval compareOperations (transitions.filter (·.1 == "checkOut"))

end Tests.Model
