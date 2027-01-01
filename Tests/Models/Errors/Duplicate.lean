import Saniwa.Syntax

rule twice (flag : Bool) : Bool
  "Returns the flag"
  flag

rule twice (flag : Bool) : Bool
  "Returns the flag again"
  flag

rule repeated (flag : Bool) (flag : Bool) : Bool
  "Takes one name twice"
  flag

rule withinLimit (member : MemberId) : Bool
  "Takes the name of a provided function"
  true
