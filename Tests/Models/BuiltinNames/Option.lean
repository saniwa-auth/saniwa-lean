import Saniwa.Syntax

rule optional (number : Int) : Option Int
  "Wraps a number"
  Some(number)
