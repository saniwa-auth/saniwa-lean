import Saniwa.Syntax

enum Refusal
  ok
  Full

event Tried { flag : Bool } from attempt

event Turned { flag : Bool } from attempt

rule attempt (flag : Bool) : Tried or Refusal records Turned
  "Records each refusal"
  require flag
    else Full [model/full] record Turned { flag : flag }
  ok Tried { flag : flag }

transition retry (flag : Bool)
  match attempt(flag)
    ok tried => disabled
    Full turned => disabled

basis model/full
  "A full shelf takes no copy"
  decision model/decision

design_decision model/decision
  "A shelf has a limit"
  reason "Space is limited"
