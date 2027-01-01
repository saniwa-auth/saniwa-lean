import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

#eval compareOperations (transitions.filter (·.1 != "checkOut"))

#guard same (transitions.map (·.1)) (declared "transitions")

end Tests.Model
