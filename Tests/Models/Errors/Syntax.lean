import Saniwa.Syntax

rule unclosed (member : MemberId) : Bool
  "Reports whether the member can borrow"
  withinLimit(member

rule after (member : MemberId) : Bool
  "Calls a rule that could not be read"
  unclosed(member)
