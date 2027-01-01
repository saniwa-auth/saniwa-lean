import Saniwa.Syntax
open Lean Elab Command Parser

namespace Saniwa

private def describe (e : Parser.Error) : String :=
  let word (s : String) := match s with
    | "identifier" => "a name"
    | "sx" => "an expression"
    | "saniwaTy" => "a type"
    | "saniwaBody" => "a rule body"
    | "saniwaStmt" => "a statement"
    | "saniwaBasis" => "a basis item such as \"applies\""
    | "string literal" => "a string"
    | "checkColGt" => "a \"match\" case indented deeper than the case around it"
    | s => s
  let unexpected := match e.unexpected with
    | "" => ""
    | "unexpected identifier" => "a name is not allowed here."
    | "unexpected end of input" => "the declaration ends too early."
    | s => match s.splitOn "unexpected token " with
      | [_, t] => s!"{(t.splitOn ";")[0]!} is not allowed here."
      | _ => s ++ "."
  let expected := e.expected.map word
  let needed := if expected.isEmpty then "" else s!"expected {", ".intercalate expected}"
  " ".intercalate ([unexpected, needed].filter (!·.isEmpty))

private def errorAt (ictx : InputContext) (pos : String.Pos.Raw) (msg : String) :
    CommandElabM Unit :=
  logMessage {
    fileName := ictx.fileName, pos := ictx.fileMap.toPosition pos,
    severity := .error, data := msg }

private def headWords : List String :=
  ["rule", "basis", "claim", "transition", "action", "attacker", "invariant", "event", "history",
    "group", "on", "identifier", "text", "enum", "union", "record", "duration", "const",
    "choices", "state", "external"] ++ sourceWords

private def wordsOf (s : String) : List String :=
  (s.splitToList Char.isWhitespace).filter (!·.isEmpty)

private def leadingName (s : String) : Option String :=
  let chars := s.toList.dropWhile Char.isWhitespace
  let name := match chars with
    | '«' :: rest => rest.takeWhile (· != '»')
    | _ => chars.takeWhile isIdRest
  if name.isEmpty then none else some (String.ofList name)

private def brokenName (source : String) : Option String :=
  let text := source.trimAsciiStart.toString
  let first := (wordsOf text).headD ""
  let rest := (text.drop first.length).toString
  if first == "basis" || first == "claim" || sourceWords.contains first then none
  else if first == "state" then some stateBlockLabel
  else if first == "on" then (leadingName rest).map fun event => (Deps.Key.handler event).label
  else if first == "attacker" then
    leadingName (rest.trimAsciiStart.drop "action".length).toString
  else leadingName rest

private partial def nextHead (ictx : InputContext) (pos : String.Pos.Raw) : String.Pos.Raw :=
  let p := ictx.fileMap.toPosition pos
  let rec go (line : Nat) : String.Pos.Raw :=
    let start := ictx.fileMap.ofPosition ⟨line, 0⟩
    if start ≥ ictx.endPos then ictx.endPos
    else
      let text := String.Pos.Raw.extract ictx.inputString start
        (ictx.fileMap.ofPosition ⟨line + 1, 0⟩)
      let indented := text.toList.head?.any Char.isWhitespace
      if !indented && headWords.contains (wordsOf text |>.headD "") then start else go (line + 1)
  go (p.line + 1)

private inductive Parsed where
  | decl (d : Syntax)
  | failed (start at_ : String.Pos.Raw) (e : Parser.Error)
  deriving Inhabited

private partial def parseAll (ictx : InputContext) (pos : String.Pos.Raw) (found : Array Parsed) :
    CommandElabM (Array Parsed) := do
  let env ← getEnv
  let pmctx : ParserModuleContext := { env, options := {} }
  let tokens := getTokenTable env
  let init := { mkParserState ictx.inputString with pos }
  let ws := whitespace.run ictx pmctx tokens init
  if ws.pos ≥ ictx.endPos then return found
  let s := (categoryParserFn `saniwaDecl).run ictx pmctx tokens ws
  match s.errorMsg with
  | none => parseAll ictx s.pos (found.push (.decl s.stxStack.back))
  | some e => parseAll ictx (nextHead ictx ws.pos) (found.push (.failed ws.pos s.pos e))

private def submitLogged (id : Nat) (d : Syntax) : CommandElabM Unit :=
  withLogging (withRef d (submit id d))

private def declarations (ictx : InputContext) (pos : String.Pos.Raw) : CommandElabM Unit := do
  let items ← parseAll ictx pos #[]
  let decls := items.filterMap fun
    | .decl d => some d
    | .failed .. => none
  let first ← announce decls
  let mut id := first
  for item in items do
    if let .failed start .. := item then
      markUnparsed <| brokenName <|
        String.Pos.Raw.extract ictx.inputString start (nextHead ictx start)
  let sources := ToCore.sourceOrder decls
  for (ref, cycle) in sources.cycles do
    logErrorAt ref s!"the \"under\" chain is circular: {", ".intercalate cycle}"
  for i in sources.order do
    if let some d := decls[i]? then submitLogged (first + i) d
  for item in items do
    match item with
    | .decl d =>
      unless isSourceKind d.getKind do submitLogged id d
      id := id + 1
    | .failed start at_ e =>
      let word := String.Pos.Raw.extract ictx.inputString start (nextHead ictx start)
      let first := (wordsOf word).headD ""
      if headWords.contains first then errorAt ictx at_ (describe e)
      else
        errorAt ictx start
          s!"a subject file may contain only {", ".intercalate headWords}. \"{first}\" is not allowed"

private def loadModel (path : String) : CommandElabM Unit := do
  let here : System.FilePath := ← getFileName
  let file := ((here.parent.getD ".") / path).toString
  let input ← IO.FS.readFile file
  let ictx := mkInputContext input file
  let (header, state, messages) ← parseHeader ictx
  separately <| withTheReader Command.Context
      (fun c => { c with fileName := file, fileMap := ictx.fileMap, cmdPos := 0 }) do
    messages.toList.forM logMessage
    let imports := (nodesOf header.raw (·.getKind == ``Parser.Module.import)).toList
    let names := imports.flatMap fun i => (nodesOf i (·.isIdent)).toList.map (·.getId)
    let loaded := (← getEnv).header.moduleNames
    unless header.raw[0].isNone && header.raw[1].isNone && names.head? == some `Saniwa.Syntax &&
        names.tail.all loaded.contains do
      errorAt ictx 0 "a subject file must start with \"import Saniwa.Syntax\", and every other import must name a module that is already loaded"
    declarations ictx state.pos
    finish

elab "load_model " path:str : command => do
  try loadModel path.getString
  catch e =>
    modifyLocal fun l => { l with broken := true }
    throw e
  markBroken

end Saniwa
