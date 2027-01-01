import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

#guard (actions.filter (·.1 == "borrow")).length == 1

#eval compareOperations (actions.filter (·.1 == "borrow"))

end Tests.Model
