import Saniwa.Syntax

rule constantOnly (number : Int) : Int
  "Reads the constant"
  number + seconds

rule callOnly (lifetime : Duration) : Int
  "Reads the seconds of a lifetime"
  seconds(lifetime)

rule constantAndCall (lifetime : Duration) : Int
  "Uses the constant and the call together"
  seconds + seconds(lifetime)
