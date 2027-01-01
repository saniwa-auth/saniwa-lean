namespace Saniwa.Model

def Set.sameMembers (α : Type) : Setoid (List α) where
  r a b := ∀ x, x ∈ a ↔ x ∈ b
  iseqv := ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

def Set (α : Type) : Type := Quotient (Set.sameMembers α)

def Map.lookup {κ ν : Type} [DecidableEq κ] (entries : List (κ × ν)) (key : κ) : Option ν :=
  (entries.find? (·.1 = key)).map (·.2)

def Map.sameLookup (κ ν : Type) : Setoid (List (κ × ν)) where
  r a b := ∀ [DecidableEq κ] (key : κ), Map.lookup a key = Map.lookup b key
  iseqv := ⟨fun _ _ _ => rfl, fun h _ key => (h key).symm, fun h k _ key => (h key).trans (k key)⟩

def Map (κ ν : Type) : Type := Quotient (Map.sameLookup κ ν)

namespace Set
variable {α : Type}

def ofList (items : List α) : Set α := Quotient.mk (sameMembers α) items

instance : Inhabited (Set α) := ⟨ofList []⟩

def map {β : Type} (f : α → β) (s : Set α) : Set β :=
  Quotient.liftOn s (fun items => ofList (items.map f)) fun a b same =>
    Quotient.sound (s := sameMembers β) fun y => by
      simp only [List.mem_map]
      exact ⟨fun ⟨x, m, e⟩ => ⟨x, (same x).mp m, e⟩, fun ⟨x, m, e⟩ => ⟨x, (same x).mpr m, e⟩⟩

variable [DecidableEq α]

instance : DecidableEq (Set α) :=
  @Quotient.decidableEq _ (sameMembers α) fun a b =>
    decidable_of_iff (a.all b.contains && b.all a.contains) <| by
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
      exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

def contains (s : Set α) (x : α) : Bool :=
  Quotient.liftOn s (fun items => items.contains x) fun _ _ same => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact same x

def insert (s : Set α) (x : α) : Set α :=
  Quotient.liftOn s (fun items => ofList (if items.contains x then items else x :: items))
    fun a b same => Quotient.sound (s := sameMembers α) fun y => by
      have member : ∀ items : List α,
          y ∈ (if items.contains x then items else x :: items) ↔ y = x ∨ y ∈ items := by
        intro items
        split
        next found =>
          exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ List.contains_iff_mem.mp found) id⟩
        next => exact List.mem_cons
      rw [member, member, same y]

def all (s : Set α) (p : α → Bool) : Bool :=
  Quotient.liftOn s (fun items => items.all p) fun _ _ same => by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h x m => h x ((same x).mpr m), fun h x m => h x ((same x).mp m)⟩

def any (s : Set α) (p : α → Bool) : Bool :=
  Quotient.liftOn s (fun items => items.any p) fun _ _ same => by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨x, m, h⟩ => ⟨x, (same x).mp m, h⟩, fun ⟨x, m, h⟩ => ⟨x, (same x).mpr m, h⟩⟩

end Set

namespace Map
variable {κ ν : Type}

def ofList (entries : List (κ × ν)) : Map κ ν := Quotient.mk (sameLookup κ ν) entries

instance : Inhabited (Map κ ν) := ⟨ofList []⟩

theorem lookup_mapValues {ν' : Type} [DecidableEq κ] (f : ν → ν') (entries : List (κ × ν))
    (key : κ) :
    lookup (entries.map fun entry => (entry.1, f entry.2)) key = (lookup entries key).map f := by
  simp [lookup, List.find?_map, Function.comp_def]

def mapValues {ν' : Type} (f : ν → ν') (m : Map κ ν) : Map κ ν' :=
  Quotient.liftOn m (fun entries => ofList (entries.map fun entry => (entry.1, f entry.2)))
    fun a b same => Quotient.sound (s := sameLookup κ ν') fun key => by
      rw [lookup_mapValues, lookup_mapValues, same key]

variable [dec : DecidableEq κ]

theorem lookup_isSome (entries : List (κ × ν)) (key : κ) :
    (lookup entries key).isSome = true ↔ key ∈ entries.map (·.1) := by
  simp [lookup, List.find?_isSome]

instance [DecidableEq ν] : DecidableEq (Map κ ν) :=
  @Quotient.decidableEq _ (sameLookup κ ν) fun a b =>
    decidable_of_iff
      ((a.map (·.1) ++ b.map (·.1)).all fun key => decide (lookup a key = lookup b key)) <| by
      rw [List.all_eq_true]
      constructor
      · intro h other key
        obtain rfl : dec = other := Subsingleton.elim _ _
        by_cases known : key ∈ a.map (·.1) ++ b.map (·.1)
        · exact of_decide_eq_true (h key known)
        · rw [List.mem_append, not_or, ← lookup_isSome, ← lookup_isSome,
            Bool.not_eq_true, Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
            Option.isNone_iff_eq_none] at known
          rw [known.1, known.2]
      · intro h key _
        exact decide_eq_true (h key)

def get? (m : Map κ ν) (key : κ) : Option ν :=
  Quotient.liftOn m (fun entries => lookup entries key) fun _ _ same => same key

def get! [Inhabited ν] (m : Map κ ν) (key : κ) : ν := (m.get? key).getD default

@[grind →] theorem get!_of_get? [Inhabited ν] {m : Map κ ν} {key : κ} {value : ν}
    (found : m.get? key = some value) : m.get! key = value := by
  simp [get!, found]

theorem lookup_put (entries : List (κ × ν)) (key : κ) (value : ν) (other : κ) :
    lookup ((key, value) :: entries.filter (·.1 ≠ key)) other =
      if other = key then some value else lookup entries other := by
  by_cases same : other = key
  · simp [lookup, same]
  · have different : ¬ key = other := fun h => same h.symm
    simp only [lookup, List.find?_cons, decide_eq_false different, same, ↓reduceIte,
      List.find?_filter]
    congr 2
    funext entry
    by_cases found : entry.1 = other
    · simp [found, same]
    · simp [found]

def put (m : Map κ ν) (key : κ) (value : ν) : Map κ ν :=
  Quotient.liftOn m (fun entries => ofList ((key, value) :: entries.filter (·.1 ≠ key)))
    fun a b same => Quotient.sound (s := sameLookup κ ν) fun {other} found => by
      obtain rfl : dec = other := Subsingleton.elim _ _
      rw [lookup_put, lookup_put, same found]

def keys (m : Map κ ν) : Set κ :=
  Quotient.liftOn m (fun entries => Set.ofList (entries.map (·.1))) fun a b same =>
    Quotient.sound (s := Set.sameMembers κ) fun key => by
      rw [← lookup_isSome, ← lookup_isSome, same key]

end Map

deriving instance DecidableEq for Except

structure Duration where seconds : Nat deriving DecidableEq, Inhabited
instance : HAdd Int Duration Int := ⟨fun t d => t + d.seconds⟩

end Saniwa.Model
