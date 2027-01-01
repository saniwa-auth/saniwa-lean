import Saniwa.Syntax

identifier Plain

enum Tone
  instInhabitedTone
  wellFormed
  value
  initial

record Names
  value : Plain
  wellFormed : Tone
  initial : Tone
  «from» : Bool

text instDecidableEqPlain

const wellFormed : Plain [catalogue/default]
  "a"

const instInhabitedPlain : Plain [catalogue/default]
  "b"

state
  value : Plain = wellFormed
  held : Names = Names { value : instInhabitedPlain, wellFormed : wellFormed, initial : initial, «from» : true }
  «open» : Bool = false

transition shut
  «open» := false
  value := held.value

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
