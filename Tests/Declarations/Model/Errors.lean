import Tests.Support
import Tests.Library
import Tests.Declarations.Model.Support

open Saniwa

/--
error: the model cannot be written, because the intermediate representation cannot express these declarations:
- isOnShelf: refers to the type Book, which the model does not declare
- isOnShelf: refers to the type BookState, which the model does not declare
- dueBy: reads the handwritten constant loanPeriod
- standing: refers to the type MemberId, which the model does not declare
- standing: calls the handwritten external function inGoodStanding
- forget: refers to World, which the model does not declare with a state block
- forget: refers to the type BookId, which the model does not declare
- forget: refers to the type Book, which the model does not declare
- clear: refers to World, which the model does not declare with a state block
- nothingLost: refers to World, which the model does not declare with a state block
- nothingLost: refers to the type BookId, which the model does not declare
- claim "A lost copy stays lost": refers to World, which the model does not declare with a state block
- claim "A lost copy stays lost": refers to the type BookId, which the model does not declare
- basis model/lost: refers to the design decision ID library/design/one-loan-per-book, which has no design_decision declaration
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Handwritten.lean"

/--
error: the model cannot be written, because the intermediate representation cannot express these declarations:
- model/decision: refers to the requirement ID library/loan/shelf, which has no requirement declaration
- basis model/shelf: refers to the requirement ID library/loan/shelf, which has no requirement declaration
- basis model/shelf: refers to the design decision ID library/design/one-loan-per-book, which has no design_decision declaration
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Registered.lean"

/--
error: the model cannot be written, because the intermediate representation cannot express these declarations:
- Code: has a length bound that is larger than 9007199254740991
- library: uses the string "https://example.org/library" as a value of the URI type HomePage, and saniwa cannot check the URI syntax
- named: has a map literal whose keys may be equal
- sets: has a map literal whose keys may be equal
- records: has a map literal whose keys may be equal
- computed: has a map literal whose keys may be equal
- table: has a map literal whose keys may be equal
- waits: refers to the type Duration, which the model does not declare
- isHome: uses the string "https://example.org" as a value of the URI type HomePage, and saniwa cannot check the URI syntax
- note: reads a map of Noted values without a let statement, and such a value has no missing value
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Values.lean"

/--
error: constraint ID without a basis: model/nowhere
---
error: the model cannot be written, because an earlier part of the file has an error
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Unmarked.lean"

/-- error: the model cannot be written, because no basis is declared for: model/nowhere -/
#guard_msgs in
isolated show_model_with
rule isOpen (flag : Bool) : Bool [model/nowhere]
  "Reports whether the desk is open"
  flag

/--
error: undefined rule or function: isShut
---
error: the model cannot be written, because an earlier part of the file has an error
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Claim.lean"

/--
error: unknown document: nowhere. A requirement ID starts with the ID of its document
---
error: the model cannot be written, because an earlier part of the file has an error
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Source.lean"

/--
error: the basis title is empty
---
error: the model cannot be written, because an earlier part of the file has an error
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Untitled.lean"

/--
error: unspecified cannot be used as an actor name
---
error: the model cannot be written, because an earlier part of the file has an error
-/
#guard_msgs in
isolated show_model_with
actor unspecified "Nobody"

/--
error: Tried or Refusal records Turned cannot be matched on, because Refusal has a case named ok
---
error: the model cannot be written, because these declarations have errors: retry
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/OutcomeCase.lean"

/--
error: undefined name: absent
---
error: the model cannot be written, because these declarations have errors: note
-/
#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Broken.lean"

#guard_msgs in
isolated show_model_after "../../Models/Declarations/Model/Keys.lean"

private def defect : String := "internal error in saniwa, not an error in your model"

#guard match Ir.Lower.serialize { history := ["Missing"] } with
  | .ok _ => false
  | .error e =>
    e == s!"{defect}: the model fails the reference check:\n$.history[0]: unknown event \"Missing\""

#guard (Ir.Lower.serialize {}).toOption.isSome

#guard match Ir.Lower.model []
    #[.typeDecl { ref := .missing, name := "Noted", shape := .identifier, basis := none },
      .event "Noted" [] "note"] with
  | .ok _ => false
  | .error e => e ==
      "the intermediate representation cannot express these declarations:\n- Noted: is both a type and an event"
