import Saniwa.Prelude
import Saniwa.Lemmas

open Saniwa.Model

private def numbers : Saniwa.Model.Set Nat := .ofList [2, 1]
private def names : Map Nat String := .ofList [(1, "one"), (2, "two")]

#guard numbers.contains 1
#guard !numbers.contains 3
#guard numbers.insert 3 == .ofList [1, 2, 3]
#guard numbers.insert 1 == numbers
#guard numbers.insert 3 != numbers
#guard numbers.all (· < 3)
#guard !numbers.all (· < 2)
#guard (default : Saniwa.Model.Set Nat).all (fun _ => false)

#guard names.get? 2 == some "two"
#guard names.get? 3 == none
#guard names.get! 1 == "one"
#guard names.get! 3 == ""
#guard names.put 1 "uno" == .ofList [(2, "two"), (1, "uno")]
#guard names.put 3 "three" == .ofList [(1, "one"), (2, "two"), (3, "three")]
#guard names.put 1 "uno" != names
#guard names.put 3 "three" != names
#guard names.keys == .ofList [2, 1]

#guard ((default : Saniwa.Model.Set Nat).insert 1).insert 2 ==
  ((default : Saniwa.Model.Set Nat).insert 2).insert 1
#guard ((default : Map Nat Nat).put 1 10).put 2 20 == ((default : Map Nat Nat).put 2 20).put 1 10
#guard (Saniwa.Model.Set.ofList [1, 1]) == .ofList [1]
#guard (Map.ofList [(1, 10), (1, 11)]) == .ofList [(1, 10)]
#guard (Map.ofList [(1, 10), (1, 11)]) != .ofList [(1, 11)]

example : (Saniwa.Model.Set.ofList [1, 2]) = .ofList [2, 1, 2] := by decide
example : (Map.ofList [(1, 10), (2, 20)]) = .ofList [(2, 20), (1, 10)] := by decide

example (s : Saniwa.Model.Set Nat) (x y : Nat) :
    (s.insert x).insert y = (s.insert y).insert x := by
  ext z
  simp only [Saniwa.Model.Set.contains_insert, Bool.or_left_comm]

example (s : Saniwa.Model.Set Nat) (x : Nat) : (s.insert x).contains x = true := by grind

example (m : Map Nat Nat) (a b x y : Nat) (apart : a ≠ b) :
    (m.put a x).put b y = (m.put b y).put a x := by
  ext key
  grind

example (m : Map Nat Nat) (key value : Nat) : (m.put key value).keys.contains key = true := by grind

example : ((Saniwa.Model.Set.ofList []).insert 4).all (· = 4) = true := by
  rw [Saniwa.Model.Set.all_eq_true]
  intro x member
  have : x = 4 := by simpa using member
  simp [this]

#guard (10 : Int) + (⟨5⟩ : Duration) == 15
#guard (-10 : Int) + (⟨5⟩ : Duration) == -5

example (time : Int) : time ≤ time + (⟨5⟩ : Duration) := by grind
