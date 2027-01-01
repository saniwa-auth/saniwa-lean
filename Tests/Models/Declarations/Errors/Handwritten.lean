import Saniwa.Syntax

const borrowed : MemberId [catalogue/default]
  "m1"

state
  open : Bool = false

enum BookState
  Gone

record HoldsWorld
  world : World

record Kept
  book : BookId
  state : Option BookState

record HoldsParchment
  sheet : Parchment

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
