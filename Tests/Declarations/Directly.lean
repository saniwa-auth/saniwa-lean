import Tests.Support
open Lean Elab Command

def processDirectly (source : String) : CommandElabM (Environment × MessageLog) := do
  let lines := (source.splitOn "\n").map fun line => if line.startsWith "import " then "" else line
  Lean.Elab.process ("\n".intercalate lines) (← getEnv) {}

def logErrorsOf (messages : MessageLog) : CommandElabM Unit := do
  for message in messages.toList do
    if message.severity == .error then logError message.data

elab "check_directly " path:str : command => do
  let here : System.FilePath := ← getFileName
  let source ← IO.FS.readFile ((here.parent.getD ".") / path.getString)
  let (direct, messages) ← processDirectly source
  logErrorsOf messages
  let saved ← getEnv
  elabCommand (← `(command| load_model $path))
  let loaded := (Saniwa.Env.coreDecls (← getEnv)).length
  setEnv saved
  logInfo m!"declarations: {(Saniwa.Env.coreDecls direct).length} directly, {loaded} loaded"

elab "errors_directly " source:str : command => do
  let (_, messages) ← processDirectly source.getString
  logErrorsOf messages
