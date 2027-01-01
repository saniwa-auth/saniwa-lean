import Tests.Support
import Tests.Library

rule outer (flag : Bool) : Bool
  "Calls a rule that is defined after the loaded file"
  inner(flag)

#guard_msgs in
load_model "../Models/Regression/Unrelated.lean"

rule inner (flag : Bool) : Bool
  "Inverts the flag"
  not flag

#guard Subject.outer false

rule waitsForTheFile (flag : Bool) : Bool
  "Calls a rule of the loaded file"
  providedInside(flag)

#guard_msgs in
load_model "../Models/Regression/ProvidesInner.lean"

#guard Subject.waitsForTheFile false

rule waiting (flag : Bool) : Bool
  "Calls a rule that is defined last"
  stillWaiting(flag) and afterAll(flag)

rule stillWaiting (flag : Bool) : Bool
  "Calls a rule that is defined last"
  afterAll(flag)

/--
error: duplicate name: stillWaiting
-/
#guard_msgs in
load_model "../Models/Regression/RepeatsOuter.lean"

rule afterAll (flag : Bool) : Bool
  "Returns the flag"
  flag

#guard Subject.waiting true

rule marked (flag : Bool) : Bool [inner/basis]
  "Returns the flag"
  flag

basis outer/basis
  "Declared outside and used in the loaded file"
  applies library/loan/shelf

#guard_msgs in
load_model "../Models/Regression/UsesOuterBasis.lean"
