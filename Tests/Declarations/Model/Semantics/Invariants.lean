import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

private def invariantCases (name : String) (lean : World → Subject.History → Bool) : List Case :=
  states.map fun (w, log) =>
    { valueCase s!"{name} in {shown (storeOf w log)}" (lean w log)
        ((Eval.invariant model name (storeOf w log)).map .bool) with
      happens := lean w log }

private def compareInvariants : IO Unit :=
  invariants.forM fun (name, lean) => exercise name (invariantCases name lean)

#eval compareInvariants

#guard same (invariants.map (·.1)) (declared "invariants")

end Tests.Model
