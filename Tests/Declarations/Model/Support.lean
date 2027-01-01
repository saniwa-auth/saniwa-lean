import Saniwa.Load

namespace Tests.Model

open Lean Elab Term Command

def modelText : CommandElabM String :=
  IO.FS.withTempFile fun _ path => do
    elabCommand (← `(command| #saniwa_model $(Syntax.mkStrLit path.toString)))
    IO.FS.readFile path

elab "model_literal%" : term => do return mkStrLit (← liftCommandElabM modelText)

elab "show_model_with " declared:command : command => do
  elabCommand declared
  discard modelText

elab "show_model_after " path:str : command => do
  elabCommand (← `(command| load_model $path))
  discard modelText

end Tests.Model
