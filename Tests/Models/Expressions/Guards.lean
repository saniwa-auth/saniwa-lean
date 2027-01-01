import Saniwa.Syntax

rule within (now : Int) (limit : Int where limit >= 0 or limit > now) : Bool
  "Takes a limit with a condition"
  now <= limit

rule checked (now : Int) (limit : Int where limit > 0 and limit <= 600 and limit >= now) : Bool
  "Takes a limit with three conditions"
  now <= limit

rule guardedUse (now : Int) : Bool
  "Calls a rule whose condition holds"
  if now >= 0 then within(now, now) else false

rule itself (number : Int) : Int
  "Returns the number"
  number

rule sameMember (first : MemberId) (second : MemberId) : Bool
  "Compares two members"
  first = second

claim "a number is at most or above a limit"
  premise itself(now) <= 5 or itself(now) > 5
  conclusion itself(now) >= 0 or 0 > itself(now)
  proof pending

claim "a member that some member equals is a member"
  premise for some member in members: sameMember(member, wanted)
  conclusion wanted in members or itself(0) > 0
  proof pending
