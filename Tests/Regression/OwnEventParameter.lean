import Tests.Support
import Tests.Library

#guard_msgs in
load_model "../Models/Regression/OwnEventParameter.lean"

open Saniwa.Model Subject

private def copy : BookId := ⟨"b1"⟩

#guard (renewTwice copy 3).at == 3
#guard (renew (some (renew none copy 1)) copy 2).at == 2

example (previous : Extended) (now : Int) : (extendTwice previous now).at = now := rfl

#guard (stampIfLater (stamp none (.ofList []) (.ofList []) 1) (.ofList []) (.ofList []) 2).at == 2
#guard (stampIfLater (stamp none (.ofList []) (.ofList []) 3) (.ofList []) (.ofList []) 2).at == 3

example (previous : Option Renewed) (book : BookId) (now : Int) :
    (renew previous book now).data = renew.raw (previous.map (·.data)) book now := rfl

#guard (advanceFromNothing 4).at == 4

example (previous : Ticked) (now : Int) (later : previous.at < now) :
    (tick previous now later).at = now := rfl
