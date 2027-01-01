import Saniwa.Syntax

identifier ReaderId

state
  readers : Set ReaderId

transition clear
  readers := readers

invariant nobody [catalogue/default]
  true

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
