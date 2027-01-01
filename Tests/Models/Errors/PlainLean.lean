import Saniwa.Syntax

def backdoor : Nat := 1

rule first (flag : Bool) : Bool
  "Returns the flag"
  flag

#exit

rule second (flag : Bool) : Bool
  "Returns the flag"
  flag

register_requirement_ids library/loan/invented

rule checked (flag : Bool) : Bool
  "Is still checked after the forbidden commands"
  flag and other
