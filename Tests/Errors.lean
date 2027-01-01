import Tests.Support
import Tests.Library

/--
error: bad indentation: indent this line by 2 spaces (it has 3)
---
error: bad indentation: indent this line by 4 spaces (it has 5)
---
error: bad indentation: indent a continuation line by at least 3 spaces (it has 2)
---
error: bad indentation: indent the fields of one record by the same number of spaces (4; this one has 6)
-/
#guard_msgs in
isolated load_model "Models/Errors/Indentation.lean"

/--
error: expected ')'
---
error: this declaration is not checked, because the definition of unclosed has an error
-/
#guard_msgs in
isolated load_model "Models/Errors/Syntax.lean"

/--
error: undefined name: other
---
error: undefined type: Copy
---
error: undefined state variable: shelves
---
error: undefined rule or function: isRetired
-/
#guard_msgs in
isolated load_model "Models/Errors/Undefined.lean"

/--
error: type mismatch: this position needs Int, but the expression is MemberId
---
error: type mismatch: this position needs MemberId, but the expression is BookId
---
error: Book has no field title
---
error: LendError has no failure value Missing. The allowed values are NotAvailable, LimitReached, Reserved
-/
#guard_msgs in
isolated load_model "Models/Errors/TypeMismatch.lean"

/--
error: duplicate name: twice
---
error: duplicate parameter name: flag
---
error: withinLimit cannot be used, because it is the name of a provided definition
-/
#guard_msgs in
isolated load_model "Models/Errors/Duplicate.lean"

/--
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
-/
#guard_msgs in
isolated load_model "Models/Errors/Recursion.lean"

/--
error: "match" is missing cases: Lent
---
error: "match" is missing cases: LimitReached, Reserved
-/
#guard_msgs in
isolated load_model "Models/Errors/MissingArm.lean"

/--
error: on BookLost does not say how these state variables change: tickets, refusals
To fix: write a statement that updates them, or list them in unchanged.
-/
#guard_msgs in
isolated load_model "Models/Errors/OnMissing.lean"

/--
error: markLent requires book.state = OnShelf for parameter book, but this is not established at this position.
Conditions known at this position:
  (none)
To fix: write "require book.state = OnShelf else <failure value>" before the call, or call markLent inside a match or if branch where book.state = OnShelf holds.
-/
#guard_msgs in
isolated load_model "Models/Errors/Unproved.lean"

/--
error: unknown requirement ID: library/loan/unknown
---
error: unknown design decision ID: library/design/unknown
---
error: unknown design decision ID: library/loan/shelf
-/
#guard_msgs in
isolated load_model "Models/Errors/UnknownId.lean"

/--
error: duplicate basis: loan/unused
---
error: constraint ID without a basis: loan/absent
---
error: no rule uses this basis: loan/unused
-/
#guard_msgs in
isolated load_model "Models/Errors/Marks.lean"

/--
error: a subject file must start with "import Saniwa.Syntax", and every other import must name a module that is already loaded
-/
#guard_msgs in
isolated load_model "Models/Errors/UnloadedImport.lean"

/--
error: a subject file must start with "import Saniwa.Syntax", and every other import must name a module that is already loaded
-/
#guard_msgs in
isolated load_model "Models/Errors/NoSyntaxImport.lean"

/--
error: a subject file must start with "import Saniwa.Syntax", and every other import must name a module that is already loaded
-/
#guard_msgs in
isolated load_model "Models/Errors/SyntaxImportNotFirst.lean"

/--
error: undefined name: other
-/
#guard_msgs in
isolated load_model "Models/Errors/EarlierError.lean"

load_model "Models/Expressible.lean"

/--
info: {"invariants":
 [{"name": "noRefusedMember",
   "formula":
   {"set": {"name": "members", "kind": "ref"},
    "param": "member",
    "op": "forall",
    "kind": "quantify",
    "body":
    {"operand":
     {"set": {"name": "refusals", "kind": "ref"},
      "kind": "contains",
      "item": {"name": "member", "kind": "ref"}},
     "kind": "not"}},
   "constraint":
   {"title": "A member has a limit on loans",
    "id": "loan/limit",
    "basis":
    [{"treatment":
      {"reason": "The limit also applies to staff.", "kind": "stricter"},
      "kind": "requirement",
      "id": "library/loan/limit"}]}}],
 "fns":
 [{"summary": "Reports whether the member can borrow",
   "returns": {"kind": "bool"},
   "params": [{"ty": {"name": "MemberId", "kind": "named"}, "name": "member"}],
   "name": "mayBorrow",
   "body":
   {"kind": "constraint",
    "constraint":
    {"title": "A member has a limit on loans",
     "id": "loan/limit",
     "basis":
     [{"treatment":
       {"reason": "The limit also applies to staff.", "kind": "stricter"},
       "kind": "requirement",
       "id": "library/loan/limit"}]},
    "body":
    {"kind": "call",
     "fn": "withinLimit",
     "args": [{"name": "member", "kind": "ref"}]}}}],
 "actions":
 [{"summary": "A member joins",
   "steps":
   [{"kind": "require",
     "cond":
     {"kind": "call",
      "fn": "mayBorrow",
      "args": [{"name": "member", "kind": "ref"}]}},
    {"variable": "members",
     "value":
     {"right":
      {"kind": "setLit",
       "items": [{"name": "member", "kind": "ref"}],
       "elem": {"name": "MemberId", "kind": "named"}},
      "left": {"name": "members", "kind": "ref"},
      "kind": "union"},
     "kind": "assign"}],
   "name": "join",
   "binds":
   [{"name": "member",
     "kind": "pick",
     "from": {"name": "members", "kind": "ref"}}]}]}
-/
#guard_msgs in
show_ir

/--
error: the intermediate representation cannot express these declarations: loseBook, markLent, lostOnce
-/
#guard_msgs in
isolated show_ir_after "Models/Inexpressible.lean"

/--
error: a subject file may contain only rule, basis, claim, transition, action, attacker, invariant, event, history, group, on, identifier, text, enum, union, record, duration, const, choices, state, external, actor, document, requirement, design_decision. "def" is not allowed
---
error: a subject file may contain only rule, basis, claim, transition, action, attacker, invariant, event, history, group, on, identifier, text, enum, union, record, duration, const, choices, state, external, actor, document, requirement, design_decision. "#exit" is not allowed
---
error: a subject file may contain only rule, basis, claim, transition, action, attacker, invariant, event, history, group, on, identifier, text, enum, union, record, duration, const, choices, state, external, actor, document, requirement, design_decision. "register_requirement_ids" is not allowed
---
error: undefined name: other
-/
#guard_msgs in
load_model "Models/Errors/PlainLean.lean"

run_cmd do
  let env ← Lean.getEnv
  if env.contains `backdoor || env.contains `Subject.backdoor then
    throwError "a subject file defined a Lean declaration"
  if (Saniwa.knownIds env .requirement).contains "library/loan/invented" then
    throwError "a subject file registered an ID"
