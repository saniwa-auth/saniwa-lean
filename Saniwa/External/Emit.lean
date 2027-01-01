import Saniwa.Emit.Context
import Saniwa.Events
open Lean Elab Command

namespace Saniwa.Emit

def externalDecl (d : Core.ExternalDecl) : CommandElabM Bool := withRef d.ref do
  let result ← tyTerm none d.returns
  let signature ← d.params.foldrM (init := result) fun p rest => do
    `($(← tyTerm none p.ty) → $rest)
  let full := Env.externalClass d.name
  let name := mkIdentFrom (Env.nameIdent d.ref) (`_root_ ++ full) (canonical := true)
  let run := mkIdent `run
  elabGenerated full (← `(command| class $name:ident where ($run : $signature)))

end Saniwa.Emit
