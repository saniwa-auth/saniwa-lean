import Saniwa.Syntax

transition touch
  seen := true

invariant calm [catalogue/default]
  seen = seen

action go
  "Touches the state"
  run touch()

union Tree
  Leaf
  Node(Tree)

record Ping
  pong : Pong

record Pong
  ping : Set Ping

record Bunch
  trees : Set Tree

state
  trees : Set Tree = {}
  seen : Bool = false

rule loops (flag : Bool) : Bool
  "Calls itself"
  loops(flag)

rule usesLoop (flag : Bool) : Bool
  "Calls a recursive rule"
  loops(flag)

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
