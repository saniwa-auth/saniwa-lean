import Tests.Support
import Tests.Declarations.Ids

/--
info: the intermediate representation does not include these declarations: ReaderId, Standing, Seat, Desk, Duration, blocked, state
---
info: {"invariants": [],
 "fns":
 [{"summary": "Reports whether the seat is free",
   "returns": {"kind": "bool"},
   "params": [{"ty": {"name": "Seat", "kind": "named"}, "name": "seat"}],
   "name": "isFree",
   "body":
   {"scrutineeTy": {"name": "Seat", "kind": "named"},
    "scrutinee": {"name": "seat", "kind": "ref"},
    "kind": "match",
    "branches":
    [{"variant": "Free", "body": {"value": true, "kind": "bool"}},
     {"variant": "Taken", "body": {"value": false, "kind": "bool"}}]}}],
 "actions":
 [{"summary": "A reader takes a seat",
   "steps":
   [{"kind": "require",
     "cond":
     {"kind": "call",
      "fn": "isFree",
      "args":
      [{"target":
        {"map": {"name": "desks", "kind": "ref"},
         "kind": "mapGet",
         "key": {"name": "reader", "kind": "ref"}},
        "name": "seat",
        "kind": "field"}]}},
    {"variable": "desks",
     "value":
     {"value":
      {"type": "Desk",
       "kind": "record",
       "fields":
       [{"value":
         {"type": "Seat",
          "payload": {"name": "reader", "kind": "ref"},
          "name": "Taken",
          "kind": "variant"},
         "name": "seat"},
        {"value": {"type": "Standing", "name": "Good", "kind": "variant"},
         "name": "standing"}]},
      "map": {"name": "desks", "kind": "ref"},
      "kind": "mapPut",
      "key": {"name": "reader", "kind": "ref"}},
     "kind": "assign"}],
   "name": "sit",
   "binds":
   [{"name": "reader",
     "kind": "pick",
     "from": {"name": "readers", "kind": "ref"}}]}]}
-/
#guard_msgs in
show_ir_after "../Models/Declarations/Lending.lean"
