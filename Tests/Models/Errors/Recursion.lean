import Saniwa.Syntax

rule itself (flag : Bool) : Bool
  "Calls itself"
  itself(flag)

rule ping (flag : Bool) : Bool
  "Calls pong"
  pong(flag)

rule pong (flag : Bool) : Bool
  "Calls ping"
  ping(flag)
