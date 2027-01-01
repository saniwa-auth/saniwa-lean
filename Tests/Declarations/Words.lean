import Saniwa.Load
import Tests.Declarations.Ids

example (identifier text enum union record duration const choices state charset length uri : Nat) :
    Nat :=
  identifier + text + enum + union + record + duration + const + choices + state + charset +
  length + uri

/-- info: reserved: [] -/
#guard_msgs in
run_cmd do
  let tokens := Lean.Parser.getTokenTable (← Lean.getEnv)
  let words := ["identifier", "text", "enum", "union", "record", "duration", "const", "choices",
    "state", "charset", "length", "uri"]
  Lean.logInfo m!"reserved: {words.filter fun w => (tokens.find? w).isSome}"

enum Drawer
  Top
  Bottom

record Slip
  drawer : Drawer
  «at» : Int

identifier SlipId

state
  slips : Map SlipId (Set (Option Drawer)) = {}

#guard (default : Saniwa.Model.Slip).drawer == .Top
#guard Saniwa.Model.World.initial.slips == .ofList []
