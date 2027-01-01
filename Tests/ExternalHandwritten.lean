import Saniwa.Lemmas
import Tests.Support
import Tests.Library

/--
error: inGoodStanding cannot be used, because it is the name of a provided definition
---
error: Desk cannot be used, because it is the name of a provided definition
---
error: the name duplicates a state variable: clock
-/
#guard_msgs in
isolated load_model "Models/Externals/Errors/Handwritten.lean"

#guard_msgs in
load_model "Models/Externals/Handwritten.lean"

open Saniwa.Model Subject

private instance deskHours : deskOpen.External := ⟨fun member => member == ⟨"ann"⟩⟩

private instance loanDesk : findLoan.External :=
  ⟨fun ticket => if ticket = ⟨"t1"⟩ then .ok ⟨"l1"⟩ else .error .Reserved⟩

#guard (loanOfTicket ⟨"t1"⟩).toOption == some ⟨"l1"⟩
#guard loanOfTicket ⟨"t2"⟩ matches .error .NotAvailable

example : [deskOpen.External] → MemberId → Bool := @deskServes

example (member : MemberId) :
    deskServes member = (inGoodStanding member && deskOpen.External.run member) := rfl

/--
info: the intermediate representation does not include these declarations: deskOpen, findLoan
---
info: {"invariants": [],
 "fns":
 [{"summary": "Uses a handwritten function and a declared one",
   "returns": {"kind": "bool"},
   "params": [{"ty": {"name": "MemberId", "kind": "named"}, "name": "member"}],
   "name": "deskServes",
   "body":
   {"right":
    {"kind": "call",
     "fn": "deskOpen",
     "args": [{"name": "member", "kind": "ref"}]},
    "op": "and",
    "left":
    {"kind": "call",
     "fn": "inGoodStanding",
     "args": [{"name": "member", "kind": "ref"}]},
    "kind": "binary"}},
  {"summary": "Returns the loan of a ticket",
   "returns":
   {"ok": {"name": "LoanId", "kind": "named"},
    "kind": "result",
    "err": {"name": "LendError", "kind": "named"}},
   "params": [{"ty": {"name": "Ticket", "kind": "named"}, "name": "ticket"}],
   "name": "loanOfTicket",
   "body":
   {"scrutineeTy":
    {"ok": {"name": "LoanId", "kind": "named"},
     "kind": "result",
     "err": {"name": "LendError", "kind": "named"}},
    "scrutinee":
    {"kind": "call",
     "fn": "findLoan",
     "args": [{"name": "ticket", "kind": "ref"}]},
    "kind": "match",
    "branches":
    [{"variant": "Ok",
      "body":
      {"value": {"name": "loan", "kind": "ref"},
       "okTy": {"name": "LoanId", "kind": "named"},
       "kind": "ok",
       "errTy": {"name": "LendError", "kind": "named"}},
      "binder": "loan"},
     {"variant": "Err",
      "body":
      {"value":
       {"type": "LendError", "name": "NotAvailable", "kind": "variant"},
       "okTy": {"name": "LoanId", "kind": "named"},
       "kind": "err",
       "errTy": {"name": "LendError", "kind": "named"}},
      "binder": "failure"}]}}],
 "actions": []}
-/
#guard_msgs in
show_ir
