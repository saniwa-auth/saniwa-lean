import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

private def fixedValues : List (String × Case) :=
  let constant {α : Type} [ToValue α] (name : String) (value : α) : String × Case :=
    (name, valueCase name value (do
      Eval.eval model {} (← (← Eval.find model "constants" name).getObjVal? "value")))
  let choice {α : Type} [ToValue α] (name : String) (value : α) : String × Case :=
    (name, valueCase name value (do
      Eval.eval model {} (← (← Eval.find model "choices" name).getObjVal? "value")))
  [ constant "loanPeriod" Saniwa.Model.loanPeriod, constant "loanLimit" Saniwa.Model.loanLimit,
    constant "staff" Saniwa.Model.staff, constant "homePage" Saniwa.Model.homePage,
    constant "spare" Saniwa.Model.spare, constant "quotas" Saniwa.Model.quotas,
    constant "firstDue" Saniwa.Model.firstDue, choice "shelves" Saniwa.Model.shelves,
    choice "conditions" Saniwa.Model.conditions, choice "newcomers" Saniwa.Model.newcomers,
    choice "usages" Saniwa.Model.usages, choice "labels" Saniwa.Model.labels ]

#eval agree "fixed values" (fixedValues.map (·.2))
#guard same (fixedValues.map (·.1)) (declared "constants" ++ declared "choices")

private def missingValues : List (String × Case) :=
  let of {α : Type} [ToValue α] [Inhabited α] (name : String) : String × Case :=
    (name, valueCase s!"missing {name}" (default : α) (do
      let ty := Json.mkObj [("kind", "named"), ("name", name)]
      Eval.missing model ty))
  [ of (α := ReaderId) "ReaderId", of (α := CopyId) "CopyId", of (α := TicketId) "TicketId",
    of (α := ShelfCode) "ShelfCode", of (α := HomePage) "HomePage", of (α := Remark) "Remark",
    of (α := Condition) "Condition", of (α := LoanError) "LoanError",
    of (α := CopyState) "CopyState",
    of (α := LabelError) "LabelError", of (α := Place) "Place", of (α := Slot) "Slot",
    of (α := Desk) "Desk", of (α := Copy) "Copy", of (α := Duration) "Duration" ]

#eval agree "missing values" (missingValues.map (·.2))
#guard same (missingValues.map (·.1)) (declared "types")

#eval agree "initial state"
  [{ label := "initial",
     expected := shown (storeOf World.initial
      { CopyLent := .ofList [], LendRefused := .ofList [] }),
     actual := (Eval.initial model).map shown }]

private partial def rewrite (f : Json → Json) (j : Json) : Json :=
  match f j with
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, rewrite f v))
  | .arr items => .arr (items.map (rewrite f))
  | other => other

private def has (j : Json) (key value : String) : Bool :=
  (j.getObjValAs? String key).toOption == some value

private def inEntry (section_ key name : String) (f : Json → Json) : Eval.Program :=
  let items := (model.json.getObjValAs? (Array Json) section_).toOption.getD #[]
  { model with
    json := model.json.setObjVal! section_ <| .arr <| items.map fun entry =>
      if has entry key name then rewrite f entry else entry }

private def totalRead : Eval.Program := inEntry "transitions" "name" "returnCopy" fun j =>
  if has j "kind" "letKey" && has j "name" "holder" then
    .mkObj [("kind", "let"), ("name", "holder"), ("value", .mkObj
      [("kind", "mapGet"), ("map", j.getObjValD "map"), ("key", j.getObjValD "key")])]
  else j

private def withoutAdditions : Eval.Program := inEntry "actions" "name" "bringBack" fun j =>
  match j.getObjVal? "additional" with
  | .ok _ => .mkObj [("kind", "run"), ("transition", j.getObjValD "transition"),
      ("args", j.getObjValD "args")]
  | .error _ => j

private def partialApplication : Eval.Program := inEntry "applications" "event" "CopyLent" fun
  | .arr items => .arr (items.filter fun s => !has s "variable" "due")
  | j => j

private def otherMissing : Eval.Program := inEntry "types" "name" "Condition" fun j =>
  if has j "kind" "variant" then j.setObjVal! "name" "Worn" else j

#guard copyIds.any fun id => states.any fun (w, log) =>
  let start := storeOf w log
  (Eval.transition totalRead "returnCopy" start [toValue id]).toOption.map (·.map shown) !=
    (Eval.transition model "returnCopy" start [toValue id]).toOption.map (·.map shown)

#guard copyIds.any fun id => states.any fun (w, log) =>
  let start := storeOf w log
  (Eval.action withoutAdditions "bringBack" start [toValue id]).toOption.map (·.map shown) !=
    (Eval.action model "bringBack" start [toValue id]).toOption.map (·.map shown)

#guard copyIds.any fun id => states.any fun (w, log) =>
  let start := storeOf w log
  let args := [toValue id, toValue ann, toValue (0 : Int)]
  (Eval.transition partialApplication "checkOut" start args).toOption.map (·.map shown) !=
    (Eval.transition model "checkOut" start args).toOption.map (·.map shown)

#guard (Eval.call otherMissing "conditionAt" [.mkMap .null [], toValue c1]).toOption !=
  (call "conditionAt" [.mkMap .null [], toValue c1]).toOption


private def swapped : Eval.Program :=
  { model with
    externals := fun name args => externals name (if name == "precedes" then args.reverse else args) }

#guard (Eval.call swapped "inOrder" [toValue c1, toValue c2]).toOption !=
  (call "inOrder" [toValue c1, toValue c2]).toOption

end Tests.Model
