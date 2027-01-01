import Saniwa.ToCore.Context
open Lean Elab Command

/-!
The declarations that a translation waits for without looking up their name.
-/

namespace Saniwa.ToCore

open Saniwa.Env

def requireStateBlock (d : Syntax) : M Unit := do
  let k := d.getKind
  if [``saniwaTransition, ``saniwaAction, ``saniwaAttack, ``saniwaInvariant, ``saniwaOn].contains k
  then await { key := .state, ref := d }
  else if [``saniwaGroup, ``saniwaClaim].contains k then
    await { key := .state, ref := d, onlyWhileComing := true }

def requireOwnEvents (d : Syntax) : M Unit := do
  unless d.getKind == ``saniwaRule do return
  for (event, maker) in (← get).outlook.events do
    if maker == declName d then await { key := .eventData event, ref := nameIdent d }

def requireSealed (ref : Syntax) (name : String) : M Unit := do
  let env ← getEnv
  if env.contains (subjectName name) then return
  let s ← get
  let coming := (s.outlook.events.find? (·.1 == name)).map (·.2)
  let some maker := (eventOf env name).map (·.maker) <|> coming | return
  unless s.inEvent || s.self == some maker do await { key := .sealed name, ref }

def requireHistory (ref : Syntax) : M Unit := await { key := .history, ref }

def requireHandler (ref : Syntax) (event : String) : M Unit := do
  unless (← get).failedHandlers.contains event do await { key := .handler event, ref }

def requireGroup (ref : Syntax) (name : String) : M Unit := await { key := .group name, ref }

partial def surveyParts (visit : TSyntax `sx → M Unit) (stx : Syntax) : M Unit := do
  let env ← getEnv
  let kinds := ((Parser.parserExtension.getState env).categories.find? `sx).map (·.kinds)
  for part in stx.getArgs do
    if (kinds.map (·.contains part.getKind)).getD false then visit ⟨part⟩
    else surveyParts visit part

def surveyed {α : Type} (fallback : M α) (x : M α) : M α := do
  unless ← surveying do return ← x
  try x catch _ => fallback

end Saniwa.ToCore
