import Saniwa.Syntax

external inGoodStanding (member : MemberId) : Bool [catalogue/default]
  "Has the name of a handwritten function"

external Desk (member : MemberId) : Bool [catalogue/default]
  "Has the name of a handwritten type"

external clock (member : MemberId) : Bool [catalogue/default]
  "Has the name of a handwritten state variable"

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
