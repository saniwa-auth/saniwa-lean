import Tests.Load

open Subject

/--
error: unsolved goals
case made
⊢ ∃ book bookId loanId now checked «book condition» «checked condition»,
    lend.raw book bookId loanId now checked «book condition» «checked condition» = Saniwa.Model.Outcome.ok ?data

case data
⊢ BookLent.Data
-/
#guard_msgs in
def viaConstructorTactic : BookLent := by constructor

/--
error: Invalid `⟨...⟩` notation: Constructor for `Subject.BookLent` is marked as private
-/
#guard_msgs in
def viaAnonymous (data : BookLent.Data) : BookLent := ⟨data, trivial⟩

/--
error: Unknown constant `Subject.BookLent.mk`
-/
#guard_msgs in
def viaName (data : BookLent.Data) := BookLent.mk data

/--
error: invalid {...} notation, constructor for `BookLent` is marked as private
-/
#guard_msgs in
def viaStructureInstance (data : BookLent.Data) : BookLent := { data := data }

/--
error: failed to synthesize instance of type class
  Inhabited BookLent

Hint: Adding the command `deriving instance Inhabited for Subject.BookLent` may allow Lean to derive the missing instance.
-/
#guard_msgs in
def viaDefault : BookLent := default

/--
error: failed to generate `Inhabited` instance for `BookLent`
-/
#guard_msgs in
deriving instance Inhabited for BookLent

theorem standingHolds (value : StandingChecked) :
    Saniwa.Model.inGoodStanding value.member = true := by
  obtain ⟨member, now, returned⟩ := value.made
  simp only [checkStanding.raw] at returned
  split at returned
  · cases same : value.data
    rw [same] at returned
    cases returned
    simpa [StandingChecked.member, same]
  · simp at returned
