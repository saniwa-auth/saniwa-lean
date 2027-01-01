import Saniwa.Syntax

event Noted { flag : Bool } from note

rule note (flag : Bool) : Noted
  "Refers to a name that does not exist"
  Noted { flag : absent }

rule fine (flag : Bool) : Bool
  "Returns the flag"
  flag
