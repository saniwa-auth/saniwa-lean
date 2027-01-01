import Saniwa.Load
open Lean Elab Command

elab "isolated " command:command : command => do
  let env ← getEnv
  try elabCommand command
  finally setEnv env

elab "show_ir" : command => do
  IO.FS.withTempFile fun _ path => do
    elabCommand (← `(command| #saniwa_ir $(Syntax.mkStrLit path.toString)))
    unless (← get).messages.hasErrors do logInfo (← IO.FS.readFile path)

elab "show_ir_after " path:str : command => do
  elabCommand (← `(command| load_model $path))
  elabCommand (← `(command| show_ir))
