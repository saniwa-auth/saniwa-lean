import Saniwa.Syntax

rule usesBoth (flag : Bool) : Bool
  "Calls a recursive rule first, and a rule that calls this one second"
  repeats(flag) and returns(flag)

rule returns (flag : Bool) : Bool
  "Calls back"
  usesBoth(flag)

rule repeats (flag : Bool) : Bool
  "Calls itself"
  repeats(flag)

rule dependsOnCycle (flag : Bool) : Bool
  "Is not a part of a cycle"
  returns(flag)

rule twoUnknown (flag : Bool) : Bool
  "Calls two rules that no declaration defines"
  first(flag) and second(flag)
