import Tests.Support
import Tests.Library
import Tests.Semantics.ExpressionVocabulary

open Lean Elab Command Saniwa.Model

private partial def idsOnly : Json → Json
  | .obj kvs => Json.mkObj <| kvs.toList.map fun (k, v) =>
      (k, if k == "constraint" then v.getObjValD "id" else idsOnly v)
  | .arr items => .arr (items.map idsOnly)
  | other => other

elab "show_bodies " path:str : command => do
  let env ← getEnv
  try
    elabCommand (← `(command| load_model $path))
    IO.FS.withTempFile fun _ file => do
      elabCommand (← `(command| #saniwa_ir $(Syntax.mkStrLit file.toString)))
      if (← get).messages.hasErrors then return
      let ir ← ofExcept (Json.parse (← IO.FS.readFile file))
      let items (key : String) : Array Json := (ir.getObjValAs? (Array Json) key).toOption.getD #[]
      let field (item : Json) (key : String) : String := (idsOnly (item.getObjValD key)).compress
      for fn in items "fns" do
        logInfo s!"{field fn "name"}: {field fn "body"}"
      for action in items "actions" do
        logInfo s!"{field action "name"}: {field action "binds"} {field action "steps"}"
  finally setEnv env

/--
info: "boundary": {"kind":"binary","left":{"kind":"binary","left":{"kind":"ref","name":"now"},"op":"le","right":{"kind":"int","value":600}},"op":"or","right":{"kind":"binary","left":{"kind":"binary","left":{"kind":"ref","name":"now"},"op":"gt","right":{"kind":"int","value":1}},"op":"and","right":{"kind":"binary","left":{"kind":"ref","name":"now"},"op":"ge","right":{"kind":"int","value":0}}}}
---
info: "lifetime": {"kind":"binary","left":{"kind":"durationSeconds","value":{"kind":"ref","name":"given"}},"op":"le","right":{"kind":"durationSeconds","value":{"fields":[{"name":"seconds","value":{"kind":"int","value":600}}],"kind":"record","type":"Duration"}}}
---
info: "listed": {"body":{"item":{"kind":"ref","name":"book"},"kind":"contains","set":{"elem":{"kind":"named","name":"BookId"},"items":[{"kind":"ref","name":"wanted"}],"kind":"setLit"}},"kind":"quantify","op":"exists","param":"book","set":{"kind":"ref","name":"lost"}}
---
info: "lentAs": {"branches":[{"body":{"kind":"bool","value":false},"variant":"OnShelf"},{"binder":"loan","body":{"kind":"binary","left":{"kind":"ref","name":"loan"},"op":"eq","right":{"kind":"ref","name":"loanId"}},"variant":"Lent"}],"kind":"match","scrutinee":{"kind":"field","name":"state","target":{"kind":"ref","name":"book"}},"scrutineeTy":{"kind":"named","name":"BookState"}}
---
info: "shelved": {"kind":"binary","left":{"body":{"kind":"binary","left":{"kind":"field","name":"state","target":{"kind":"ref","name":"book"}},"op":"eq","right":{"kind":"variant","name":"OnShelf","type":"BookState"}},"constraint":"output/shelf","kind":"constraint"},"op":"and","right":{"kind":"binary","left":{"kind":"field","name":"reservedFor","target":{"kind":"ref","name":"book"}},"op":"eq","right":{"inner":{"kind":"named","name":"MemberId"},"kind":"none"}}}
---
info: "flat": {"branches":[{"body":{"kind":"int","value":0},"variant":"Ok"},{"binder":"failure","body":{"branches":[{"body":{"kind":"int","value":1},"variant":"Unreadable"},{"binder":"mark","body":{"kind":"field","name":"shelf","target":{"kind":"ref","name":"mark"}},"variant":"Foreign"}],"kind":"match","scrutinee":{"kind":"ref","name":"failure"},"scrutineeTy":{"kind":"named","name":"MarkError"}},"variant":"Err"}],"kind":"match","scrutinee":{"args":[{"kind":"ref","name":"ticket"}],"fn":"parseMark","kind":"call"},"scrutineeTy":{"err":{"kind":"named","name":"MarkError"},"kind":"result","ok":{"kind":"named","name":"BookId"}}}
---
info: "whole": {"branches":[{"body":{"kind":"int","value":0},"variant":"Ok"},{"binder":"failure","body":{"kind":"field","name":"shelf","target":{"kind":"ref","name":"failure"}},"variant":"Err"}],"kind":"match","scrutinee":{"args":[{"kind":"ref","name":"ticket"}],"fn":"scanShelf","kind":"call"},"scrutineeTy":{"err":{"kind":"named","name":"ShelfMark"},"kind":"result","ok":{"kind":"named","name":"BookId"}}}
---
info: "scan": [{"from":{"kind":"ref","name":"tickets"},"kind":"pick","name":"ticket"}] [{"branches":[{"binder":"book","steps":[{"kind":"assign","value":{"kind":"union","left":{"kind":"ref","name":"lost"},"right":{"elem":{"kind":"named","name":"BookId"},"items":[{"kind":"ref","name":"book"}],"kind":"setLit"}},"variable":"lost"}],"variant":"Ok"},{"binder":"failure","steps":[{"kind":"assign","value":{"kind":"field","name":"shelf","target":{"kind":"ref","name":"failure"}},"variable":"clock"}],"variant":"Err"}],"kind":"match","scrutinee":{"args":[{"kind":"ref","name":"ticket"}],"fn":"scanShelf","kind":"call"},"scrutineeTy":{"err":{"kind":"named","name":"ShelfMark"},"kind":"result","ok":{"kind":"named","name":"BookId"}}}]
---
info: "writeOff": [{"from":{"kind":"mapKeys","map":{"kind":"ref","name":"loans"}},"kind":"pick","name":"loanId"},{"kind":"let","name":"loan","value":{"key":{"kind":"ref","name":"loanId"},"kind":"mapGet","map":{"body":{"kind":"ref","name":"loans"},"constraint":"output/shelf","kind":"constraint"}}}] [{"kind":"assign","value":{"kind":"union","left":{"kind":"ref","name":"lost"},"right":{"elem":{"kind":"named","name":"BookId"},"items":[{"kind":"field","name":"book","target":{"kind":"ref","name":"loan"}}],"kind":"setLit"}},"variable":"lost"}]
-/
#guard_msgs in
show_bodies "Models/Expressions/Output.lean"

/--
error: the number 9007199254740992 is too large. The largest number is 9007199254740991
---
error: the number 9007199254740992 is too large. The largest number is 9007199254740991
---
error: Duration(...) takes a whole number written in digits, such as Duration(600)
---
error: type mismatch: this position needs Duration, but the expression is Int
---
error: seconds cannot be used, because it is the name of a provided definition
---
error: cannot determine the type of {...}. Use it where a Set or a Map type is expected
---
error: type mismatch: this position needs Int, but the expression is a Set
---
error: type mismatch: this position needs Set MemberId, but the expression is a Map
---
error: this position needs Map MemberId Int. Write the entries as {key => value}
---
error: type mismatch: this position needs BookId, but the expression is MemberId
---
error: duplicate key in a Map: (member)
---
error: duplicate key in a Map: (1 [errors/part])
---
error: BookState has no case Gone
---
error: case OnShelf of BookState carries no value, so write = OnShelf instead
---
error: write Some(name) after "is"
---
error: type mismatch: this position needs Bool, but the expression is Int
---
error: type mismatch: this position needs Int, but the expression is MemberId
---
error: the range of "for some" must be a Set, but this expression is Int
---
error: "match" is missing cases: Foreign
---
error: BookId or MarkError has no case Gone
---
error: "match" cannot use both "error" and the case Unreadable of MarkError. Use one of the two forms
---
error: BookId or ShelfMark has no case NotFound
---
error: BookId or ClashingError cannot be matched on, because ClashingError has a case named error
---
error: "match" is missing cases: Foreign
---
error: constraint ID without a basis: errors/absent
-/
#guard_msgs in
isolated load_model "Models/Expressions/Errors.lean"

/--
error: the intermediate representation cannot express these declarations: dueTable, emptyTable, dueOf, clear, noBooks
-/
#guard_msgs in
isolated show_ir_after "Models/Expressions/Maps.lean"

load_model "Models/Expressions/Maps.lean"

def reader : MemberId := ⟨"m1"⟩
def other : MemberId := ⟨"m2"⟩

#guard (Subject.dueTable reader other).get? reader == some 1
#guard (Subject.dueTable reader other).get? other == some 2
#guard (Subject.dueTable reader reader).get? reader == some 2
#guard (Subject.emptyTable reader).get? reader == none
#guard !(Subject.emptyMembers reader).contains reader
#guard (Subject.dueOf reader true).get? reader == some 2
#guard (Subject.dueOf reader false).get? reader == some 3

load_model "Models/Expressions/Guards.lean"

#guard Subject.guardedUse 0
#guard !Subject.guardedUse (Int.negSucc 0)

example : (now limit : Int) → limit ≥ 0 ∨ limit > now → Bool := Subject.within
example : (now limit : Int) → (limit > 0 ∧ limit ≤ 600) ∧ limit ≥ now → Bool := Subject.checked

example : Claim.«a number is at most or above a limit» =
    ∀ now : Int,
      decide (Subject.itself now ≤ 5) = true ∨ decide (Subject.itself now > 5) = true →
        decide (Subject.itself now ≥ 0) = true ∨ decide (0 > Subject.itself now) = true := rfl
