import Saniwa.Syntax

identifier CardNumber

state
  cards : Set CardNumber = {}

external cards (card : CardNumber) : Bool [catalogue/default]
  "Has the name of a state variable"

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
