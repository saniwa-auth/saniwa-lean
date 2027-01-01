import Tests.Support
import Tests.Library

open Lean Elab Command Saniwa.Model

elab "rejected_lines " path:str : command => do
  let env ← getEnv
  let earlier := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand (← `(command| load_model $path))
  let errors := (← get).messages.toList.filter (·.severity == .error)
  modify fun s => { s with messages := earlier }
  setEnv env
  let here : System.FilePath := ← getFileName
  let lines := (← IO.FS.readFile ((here.parent.getD ".") / path.getString)).splitOn "\n"
  for error in errors do
    logInfo s!"{(lines.getD (error.pos.line - 1) "").trimAscii}: {← error.data.toString}"

/--
info: require flag: this condition has no basis. Write [ID], or call a rule that has a basis
---
info: require first and not second: this condition has no basis. Write [ID], or call a rule that has a basis
---
info: require for some other in members: other = member: this condition has no basis. Write [ID], or call a rule that has a basis
---
info: require echoFlag(flag): this condition has no basis. Write [ID], or call a rule that has a basis
---
info: require throughOnShelf(book): this condition has no basis. Write [ID], or call a rule that has a basis
-/
#guard_msgs in
rejected_lines "Models/Bases/Rejected.lean"

load_model "Models/Bases/Accepted.lean"

#guard (Subject.wholeCondition true true) == .ok true
#guard (Subject.partOfAnd true false) == .error .NotAvailable

section IntendedLimitation

#guard_msgs in
load_model "Models/Bases/IntendedLimitation.lean"

/--
info: require not refused: this condition has no basis. Write [ID], or call a rule that has a basis
-/
#guard_msgs in
rejected_lines "Models/Bases/SplitRejected.lean"

load_model "Models/Bases/Split.lean"

private def books : List Book :=
  [{ state := .OnShelf, reservedFor := none }, { state := .Lent ⟨"l1"⟩, reservedFor := none }]

#guard books.all fun book => [false, true].all fun refused =>
  Subject.lendableJoined book refused == Subject.lendableSplit book refused

end IntendedLimitation
