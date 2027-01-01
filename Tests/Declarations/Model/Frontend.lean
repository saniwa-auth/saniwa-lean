import Lean.Elab.Frontend
import Tests.Declarations.Model.Support

namespace Tests.Model

open Lean Elab Command

elab "run_file " path:str : command => do
  let here : System.FilePath := ← getFileName
  let file := (here.parent.getD ".") / path.getString
  let (messages, written) ← IO.FS.withTempFile fun _ output => do
    let text := (← IO.FS.readFile file).replace "OUTPUT" output.toString
    let input := Parser.mkInputContext text "fixture"
    let (_, parser, header) ← Parser.parseHeader input
    let run ← IO.processCommands input parser (Command.mkState (← getEnv) header (← getOptions))
    return (run.commandState.messages.toList, !(← IO.FS.readFile output).isEmpty)
  for message in messages do
    if message.severity == .error then
      logError s!"line {message.pos.line}: {← message.data.toString}"
  logInfo (if written then "a model is written" else "nothing is written")

elab "show_model_dropping " "[" declared:command,+ "]" : command => do
  let earlier := (← get).messages
  for command in declared.getElems do
    elabCommand command
    modify fun s => { s with messages := earlier }
  discard modelText

end Tests.Model
