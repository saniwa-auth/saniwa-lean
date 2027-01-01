import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

#eval compareOperations (actions.filter (·.1 != "borrow"))

#guard same (actions.map (·.1)) (declared "actions")

end Tests.Model
