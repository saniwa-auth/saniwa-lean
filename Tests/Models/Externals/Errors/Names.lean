import Saniwa.Syntax

identifier CardNumber

external twice (card : CardNumber) : Bool [catalogue/default]
  "Declared two times"

external twice (card : CardNumber) : Bool [catalogue/default]
  "Declared two times"

rule twice (card : CardNumber) : Bool
  "Has the name of a function"
  true

rule checked (card : CardNumber) : Bool
  "Declared before a function with its name"
  true

external checked (card : CardNumber) : Bool [catalogue/default]
  "Has the name of a rule"

const limit : Int [catalogue/default]
  3

external limit (card : CardNumber) : Bool [catalogue/default]
  "Has the name of a constant"

external CardNumber (card : CardNumber) : Bool [catalogue/default]
  "Has the name of a type"

external keys (card : CardNumber) : Bool [catalogue/default]
  "Has a provided name"

external cards (card : CardNumber) : Bool [catalogue/default]
  "Has the name of a state variable"

state
  cards : Set CardNumber = {}
  twice : Set CardNumber = {}

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
