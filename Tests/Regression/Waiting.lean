import Tests.Support
import Tests.Library

rule outer (book : BookId) : Bool
  "Calls a rule that is defined later"
  inner(book)

rule marked (flag : Bool) : Bool [late/basis]
  "Returns the flag"
  flag

claim "The later rule holds"
  premise true
  conclusion inner(book)
  proof pending

/--
error: the intermediate representation cannot be written, because these declarations are still waiting: outer, claim "The later rule holds"
-/
#guard_msgs in
show_ir

/--
error: the claims cannot be checked, because these declarations are still waiting: outer, claim "The later rule holds"
-/
#guard_msgs in
#check_claims

rule inner (book : BookId) : Bool
  "Holds for every book"
  book = book

/--
error: the intermediate representation cannot be written, because no basis is declared for: late/basis
-/
#guard_msgs in
show_ir

basis late/basis
  "The flag is returned"
  applies library/loan/shelf

#guard_msgs (drop info) in
isolated show_ir
