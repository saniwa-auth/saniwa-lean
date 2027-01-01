import Saniwa.Syntax

state
  ready : Bool = false

state
  closed : Bool = false

const ready : Bool [catalogue/default]
  true

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
