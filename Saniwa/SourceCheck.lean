import Lean
open Lean Elab Command Parser

namespace Saniwa.SourceCheck

structure Seen where
  tail : Option String.Pos.Raw := none
  broken : Bool := false
  deriving Inhabited

private def input : CommandElabM InputContext := do
  return mkInputContext (← getFileMap).source (← getFileName)

-- Lean reports a syntax error outside every command, so the commands themselves do not show it.
private partial def errorBetween (ictx : InputContext) (pos target : String.Pos.Raw) :
    CommandElabM Bool := do
  let scope ← getScope
  let pmctx : ParserModuleContext := {
    env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  let rec go (pos : String.Pos.Raw) : Bool :=
    let space := whitespace.run ictx pmctx (getTokenTable pmctx.env)
      { mkParserState ictx.inputString with pos }
    if space.pos ≥ target then false
    else
      let (command, state, messages) := parseCommand ictx pmctx { pos } {}
      if messages.hasErrors || command.hasMissing then true
      else if command.getTailPos?.any (· > target) || state.pos ≤ pos then false
      else go state.pos
  return go pos

private def errorBefore (seen : Seen) (target : String.Pos.Raw) : CommandElabM Bool := do
  let ictx ← input
  match seen.tail with
  | some tail => errorBetween ictx tail target
  | none =>
    let (_, header, messages) ← parseHeader ictx
    if messages.hasErrors then return true
    errorBetween ictx header.pos target

private def observe (seen : Seen) (command : Syntax) : CommandElabM Seen := do
  if seen.broken || isTerminalCommand command then return seen
  let (some start, some tail) := (command.getPos?, command.getTailPos?)
    | return { seen with broken := command.hasMissing }
  return { tail := some tail, broken := command.hasMissing || (← errorBefore seen start) }

initialize linter : StatefulLinter Seen Unit ←
  registerStatefulLinter ({} : Seen) (post := fun command seen _ _ _ => observe seen command)

def syntaxErrorAbove : CommandElabM Bool := do
  let states ← prevLinterStatesTask (← get).prevLinterStates
  let seen : Seen := linter.prevState states.get
  if seen.broken then return true
  let some start := (← getRef).getPos? | return false
  errorBefore seen start

end Saniwa.SourceCheck
