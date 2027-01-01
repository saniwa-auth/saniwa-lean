import Tests.Support
import Tests.Vocabulary

register_requirement_ids library/loan/shelf

load_model "../Models/Sources/Subject.lean"

open Lean Saniwa

/--
info: {"basis":[{"id":"library-catalog/loan/child","kind":"requirement","treatment":{"kind":"asRequired"}},{"id":"library/loan/shelf","kind":"requirement","treatment":{"kind":"asRequired"}},{"id":"library/design/catalog","kind":"decision"}],"id":"loan/shelf","title":"Only a book on the shelf can be lent"}
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  unless Env.requirementMandatory env "library-catalog/loan/child" == some true do
    throwError "the child does not take the strength of its parent"
  let some basis := (registry env).bases["loan/shelf"]? | throwError "no basis"
  logInfo basis.compress

/--
error: the intermediate representation cannot express these declarations: Librarian, library-catalog, library-catalog/loan/parent, library-catalog/loan/child, library/design/catalog
-/
#guard_msgs in
show_ir

/--
error: unknown requirement ID: library-catalog/loan/chlid
---
error: unknown design decision ID: library/design/catalgo
---
error: unknown requirement ID: library/loan/shelv
-/
#guard_msgs in
isolated load_model "../Models/Sources/Typo.lean"

/--
error: the "under" chain is circular: library-cycle/loan/first, library-cycle/loan/second
---
error: the "under" chain is circular: library-cycle/loan/self
---
error: unknown requirement ID: library-cycle/loan/first
-/
#guard_msgs in
isolated load_model "../Models/Sources/Cycle.lean"

/--
error: unknown document: library-parse. A requirement ID starts with the ID of its document
---
error: expected a document ID (a word that starts with a letter and has no /)
---
error: expected 'MUST', 'REQUIRED', 'SHALL', 'SHOULD', 'RECOMMENDED', 'NOT', 'MAY', 'OPTIONAL', 'none'
-/
#guard_msgs in
isolated load_model "../Models/Sources/Parse.lean"
