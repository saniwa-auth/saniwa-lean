import Saniwa.Prelude

namespace Saniwa.Model

@[grind =] theorem add_duration (time : Int) (duration : Duration) :
    time + duration = time + (duration.seconds : Int) := rfl

namespace Set
variable {α : Type} [DecidableEq α]

@[simp, grind =] theorem contains_ofList (items : List α) (x : α) :
    (ofList items).contains x = items.contains x := rfl

@[ext] theorem ext {s t : Set α} (same : ∀ x, s.contains x = t.contains x) : s = t := by
  induction s using Quotient.ind
  induction t using Quotient.ind
  refine Quotient.sound (s := sameMembers α) fun x => ?_
  rw [← List.contains_iff_mem, ← List.contains_iff_mem]
  exact Bool.eq_iff_iff.mp (same x)

@[simp, grind =] theorem contains_insert (s : Set α) (x y : α) :
    (s.insert x).contains y = (y == x || s.contains y) := by
  induction s using Quotient.ind with
  | _ items =>
    change (if items.contains x then items else x :: items).contains y
      = (y == x || items.contains y)
    split
    next found =>
      by_cases same : y = x
      · subst same; rw [found, Bool.or_true]
      · rw [beq_false_of_ne same, Bool.false_or]
    next => exact List.contains_cons

theorem all_eq_true (s : Set α) (p : α → Bool) :
    s.all p = true ↔ ∀ x, s.contains x = true → p x = true := by
  induction s using Quotient.ind with
  | _ items =>
    change items.all p = true ↔ ∀ x, items.contains x = true → p x = true
    simp only [List.all_eq_true, List.contains_iff_mem]

theorem all_eq_false (s : Set α) (p : α → Bool) :
    s.all p = false ↔ ∃ x, s.contains x = true ∧ p x = false := by
  rw [← Bool.not_eq_true, all_eq_true]
  simp [Classical.not_forall]

theorem any_eq_true (s : Set α) (p : α → Bool) :
    s.any p = true ↔ ∃ x, s.contains x = true ∧ p x = true := by
  induction s using Quotient.ind with
  | _ items =>
    change items.any p = true ↔ ∃ x, items.contains x = true ∧ p x = true
    simp only [List.any_eq_true, List.contains_iff_mem]

theorem any_eq_false (s : Set α) (p : α → Bool) :
    s.any p = false ↔ ∀ x, s.contains x = true → p x = false := by
  rw [← Bool.not_eq_true, any_eq_true]
  simp

omit [DecidableEq α] in
@[simp, grind =] theorem all_ofList (items : List α) (p : α → Bool) :
    (ofList items).all p = items.all p := rfl

theorem insert_ofList (items : List α) (x : α) :
    (ofList items).insert x = ofList (if items.contains x then items else x :: items) := rfl

end Set

namespace Map
variable {κ ν : Type} [dec : DecidableEq κ]

@[simp, grind =] theorem get?_ofList (entries : List (κ × ν)) (key : κ) :
    (ofList entries).get? key = lookup entries key := rfl

@[ext] theorem ext {m n : Map κ ν} (same : ∀ key, m.get? key = n.get? key) : m = n := by
  induction m using Quotient.ind
  induction n using Quotient.ind
  refine Quotient.sound (s := sameLookup κ ν) fun {other} key => ?_
  obtain rfl : dec = other := Subsingleton.elim _ _
  exact same key

@[simp, grind =] theorem get?_put (m : Map κ ν) (key : κ) (value : ν) (other : κ) :
    (m.put key value).get? other = if other = key then some value else m.get? other := by
  induction m using Quotient.ind
  exact lookup_put _ key value other

@[simp, grind =] theorem contains_keys (m : Map κ ν) (key : κ) :
    m.keys.contains key = (m.get? key).isSome := by
  induction m using Quotient.ind with
  | _ entries =>
    rw [Bool.eq_iff_iff]
    change (entries.map (·.1)).contains key = true ↔ (lookup entries key).isSome = true
    rw [List.contains_iff_mem, lookup_isSome]

@[grind →] theorem of_get?_eq_some [Inhabited ν] {m : Map κ ν} {key : κ} {value : ν}
    (found : m.get? key = some value) : m.keys.contains key = true ∧ m.get! key = value := by
  constructor
  · rw [contains_keys, found]; rfl
  · simp [get!, found]

@[simp, grind =] theorem get!_put [Inhabited ν] (m : Map κ ν) (key : κ) (value : ν) (other : κ) :
    (m.put key value).get! other = if other = key then value else m.get! other := by
  simp only [get!, get?_put]
  split <;> rfl

@[simp, grind =] theorem keys_ofList (entries : List (κ × ν)) :
    (ofList entries).keys = Set.ofList (entries.map (·.1)) := rfl

theorem put_ofList (entries : List (κ × ν)) (key : κ) (value : ν) :
    (ofList entries).put key value = ofList ((key, value) :: entries.filter (·.1 ≠ key)) := rfl

end Map

end Saniwa.Model
