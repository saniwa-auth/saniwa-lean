import Tests.Support
open Lean Elab Command

/-!
Loads a model in the order of the file and in the reverse order, and compares the definitions.
Every declaration of the file starts in the first column, and its other lines are indented.
-/

namespace Tests.Orders

private def reversed (source : String) : String :=
  let chunks := (source.splitOn "\n").foldl (init := ([] : List String)) fun chunks line =>
    match chunks with
    | current :: rest =>
      if line.isEmpty || line.startsWith " " then (current ++ "\n" ++ line) :: rest
      else line :: current :: rest
    | [] => [line]
  match chunks.reverse with
  | header :: declarations => "\n\n".intercalate (header :: declarations.reverse) ++ "\n"
  | [] => ""

private partial def inlined (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n levels =>
      if Meta.isMatcherCore env n || n.isInternalDetail then
        (env.find? n).bind fun info =>
          (info.value? (allowOpaque := true)).map fun value =>
            inlined env (value.instantiateLevelParams info.levelParams levels)
      else none
    | _ => none

private def generated (env : Environment) (n : Name) : Bool :=
  Meta.isMatcherCore env n || n.isInternalDetail ||
    match n with
    | .str _ last => last.startsWith "eq_" || last.startsWith "match_" || last == "congr_simp"
    | _ => false

structure Loaded where
  messages : List String
  definitions : Std.HashMap Name (Expr × Option Expr)

private def load (path : String) : CommandElabM Loaded := do
  let before ← get
  try
    modify fun s => { s with messages := {} }
    elabCommand (← `(command| load_model $(Syntax.mkStrLit path)))
    let messages ← (← get).messages.toList.mapM fun m => m.data.toString
    let env ← getEnv
    let definitions := env.constants.map₂.foldl (init := {}) fun found name info =>
      if [`Subject, `Claim, `Saniwa.Model, `SaniwaInstances, `SubjectInstances].any
          (·.isPrefixOf name) && !before.env.contains name && !generated env name then
        let value := match info with
          | .thmInfo _ => none
          | _ => info.value?.map (inlined env)
        found.insert name (inlined env info.type, value)
      else found
    return { messages, definitions }
  finally set before

elab "load_in_both_orders " path:str : command => do
  let here : System.FilePath := ← getFileName
  let file := ((here.parent.getD ".") / path.getString).toString
  let source ← IO.FS.readFile file
  let written ← load path.getString
  IO.FS.withTempFile fun handle temporary => do
    handle.putStr (reversed source)
    handle.flush
    let opposite ← load temporary.toString
    for message in written.messages do logError m!"in the written order: {message}"
    for message in opposite.messages do logError m!"in the reverse order: {message}"
    let names := (written.definitions.keys ++ opposite.definitions.keys).eraseDups
    let different := names.filter fun n =>
      written.definitions[n]? != opposite.definitions[n]?
    unless different.isEmpty do
      logError m!"these definitions differ between the orders: {different.toArray.qsort Name.lt}"
    logInfo s!"compared {names.length} definitions"

end Tests.Orders
