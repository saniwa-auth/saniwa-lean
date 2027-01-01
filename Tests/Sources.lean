import Tests.Support
import Tests.Vocabulary
import Tests.Sources.Standards
import Tests.Sources.Library

open Lean Saniwa Saniwa.Core

private def expectEq {α : Type} [BEq α] [Repr α] (actual expected : α) :
    Elab.Command.CommandElabM Unit :=
  unless actual == expected do throwError "expected {repr expected}, but got {repr actual}"

run_cmd do
  let env ← getEnv
  expectEq (Env.actorOf env "AS") (some ⟨"AS", "Authorization Server"⟩)
  expectEq (Env.documentOf env "rfc6749") (some
    { id := "rfc6749", title := "The OAuth 2.0 Authorization Framework", version := "RFC 6749",
      date := "2012-10-01", status := .standard,
      url := "https://www.rfc-editor.org/rfc/rfc6749",
      keywords := some ⟨"1.9", "are to be interpreted as described in [RFC2119]"⟩ })
  expectEq (Env.documentOf env "library-rules") (some
    { id := "library-rules", title := "Lending rules of the town library", version := "2",
      date := "2024-02-29", status := .draft, url := "https://example.org/library/rules",
      keywords := some ⟨"1", "The words MUST and MAY have the meanings of RFC 2119"⟩ })
  expectEq ((Env.documentOf env "library-notes").map (·.keywords)) (some none)
  expectEq (Env.requirementOf env "rfc6749/code/reuse-denied") (some
    { id := "rfc6749/code/reuse-denied", title := "Reject a reused authorization code",
      document := "rfc6749", «section» := "4.1.2", level := .must, under := none,
      subject := .actor "AS", condition := "An authorization code is used more than once",
      quote := "If an authorization code is used more than once, the authorization server MUST deny the request",
      verified := true })
  expectEq ((Env.requirementOf env "rfc6749/code/single-use").map (·.quote))
    (some "The client MUST NOT use the authorization code more than once.")
  expectEq ((Env.requirementOf env "rfc6749/code/single-use").map (·.level)) (some .mustNot)
  expectEq ((Env.requirementOf env "rfc7636/verify/mismatch").map (·.quote))
    (some "If the values are not equal, an error response indicating \"invalid_grant\" as described in Section 5.2 of [RFC6749] MUST be returned.")
  expectEq ((Env.requirementOf env "rfc6749/token/code-valid").map fun r => (r.level, r.under))
    (some (.none, some "rfc6749/token/validate"))
  expectEq ((Env.requirementOf env "library-rules/loan/check/card/photo").map (·.subject))
    (some .unspecified)
  expectEq ((Env.requirementOf env "library-rules/loan/check/renewal/reminder").map (·.verified))
    (some false)
  expectEq ((Env.requirementOf env "library-rules/loan/shelf").map (·.verified)) (some true)
  expectEq (Env.designDecisionOf env "library/design/reuse") (some
    { id := "library/design/reuse", summary := "Revoke tokens when a code is reused",
      reason := "A reused code shows that the code leaked",
      relates := ["rfc6749/code/reuse-denied", "rfc6749/code/reuse-revokes"] })
  expectEq ((Env.designDecisionOf env "library/design/one-loan-per-book").map (·.relates))
    (some [])
  for (id, mandatory) in [("rfc6749/code/reuse-denied", some true),
      ("rfc6749/code/single-use", some true), ("rfc6749/code/reuse-revokes", some false),
      ("rfc6749/token/code-valid", some true), ("library-rules/loan/check", some true),
      ("library-rules/loan/check/renewal", some false),
      ("library-rules/loan/check/renewal/reminder", some false),
      ("library-rules/loan/check/card", some true),
      ("library-rules/loan/check/card/photo", some true),
      ("library-rules/loan/shelf", some false), ("rfc6749/unknown", none)] do
    expectEq (id, Env.requirementMandatory env id) (id, mandatory)
  expectEq (Env.clashes env) []

#guard Level.all.filter (·.mandatory) == [.must, .mustNot, .required, .shall, .shallNot]

example (actor document requirement design_decision version date status standard draft url
    keywords level under subject quote verified yes none MUST NOT REQUIRED SHALL SHOULD
    RECOMMENDED MAY OPTIONAL relates reason unspecified : Nat) : Nat :=
  actor + document + requirement + design_decision + version + date + status + standard + draft +
  url + keywords + level + under + subject + quote + verified + yes + none + MUST + NOT +
  REQUIRED + SHALL + SHOULD + RECOMMENDED + MAY + OPTIONAL + relates + reason + unspecified

/-- error: duplicate actor: AS -/
#guard_msgs in
actor AS "Another server"

/-- error: unspecified cannot be used as an actor name -/
#guard_msgs in
actor unspecified "Nobody"

/-- error: a name cannot contain "." -/
#guard_msgs in
actor Lending.Desk "Lending desk"

/-- error: the actor title is empty -/
#guard_msgs in
actor Counter "  "

/-- error: duplicate document ID: rfc6749 -/
#guard_msgs in
document rfc6749
  "Again"
  version "1"
  date "2012-10-01"
  status standard
  url "https://example.org"
  keywords none

/-- error: "2012-10" is not a date in the form YYYY-MM-DD -/
#guard_msgs in
document month-only
  "A date without a day"
  version "1"
  date "2012-10"
  status standard
  url "https://example.org"
  keywords none

/-- error: "2023-02-29" is not a date in the form YYYY-MM-DD -/
#guard_msgs in
document no-such-day
  "A day that does not exist"
  version "1"
  date "2023-02-29"
  status standard
  url "https://example.org"
  keywords none

/-- error: the keywords statement is empty -/
#guard_msgs in
document empty-keywords
  "An empty statement"
  version "1"
  date "2024-01-01"
  status standard
  url "https://example.org"
  keywords "1" ""

/-- error: duplicate requirement ID: rfc6749/code/reuse-denied -/
#guard_msgs in
requirement rfc6749/code/reuse-denied
  "Again"
  section "1"
  level MUST
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: unknown document: rfc9999. A requirement ID starts with the ID of its document -/
#guard_msgs in
requirement rfc9999/code/x
  "No document"
  section "1"
  level MUST
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: a requirement ID cannot have an empty part: rfc6749/code/ -/
#guard_msgs in
requirement rfc6749/code/
  "Empty part"
  section "1"
  level MUST
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: document library-notes declares no keywords, so the level must be none -/
#guard_msgs in
requirement library-notes/loan/limit
  "A level without keywords"
  section "1"
  level SHOULD NOT
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: unknown requirement ID: rfc6749/code/absent -/
#guard_msgs in
requirement rfc6749/code/child
  "An unknown parent"
  section "1"
  level none
  under rfc6749/code/absent
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: requirement rfc7636/verify/mismatch belongs to another document: rfc7636 -/
#guard_msgs in
requirement rfc6749/code/child
  "A parent in another document"
  section "1"
  level none
  under rfc7636/verify/mismatch
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: the "under" chain is circular: rfc6749/code/child -/
#guard_msgs in
requirement rfc6749/code/child
  "Its own parent"
  section "1"
  level none
  under rfc6749/code/child
  subject unspecified
  when "Always"
  quote "Text"
  verified no

/-- error: unknown actor: OP -/
#guard_msgs in
requirement rfc6749/code/child
  "An unknown subject"
  section "1"
  level MUST
  subject OP
  when "Always"
  quote "Text"
  verified no

/-- error: the quote is empty -/
#guard_msgs in
requirement rfc6749/code/child
  "An empty quote"
  section "1"
  level MUST
  subject unspecified
  when "Always"
  quote "
    "
  verified no

/-- error: duplicate design decision ID: library/design/reuse -/
#guard_msgs in
design_decision library/design/reuse "Again"
  reason "Again"

/-- error: unknown requirement ID: rfc6749/code/reuse-denid -/
#guard_msgs in
design_decision library/design/typo "A typo"
  reason "Text"
  relates rfc6749/code/reuse-denid

/-- error: rfc6749/code/reuse-denied appears twice in relates -/
#guard_msgs in
design_decision library/design/twice "Twice"
  reason "Text"
  relates rfc6749/code/reuse-denied rfc6749/code/reuse-denied

/-- error: the reason is empty -/
#guard_msgs in
design_decision library/design/silent "Silent"
  reason ""

/-- error: bad indentation: indent this line by 2 spaces (it has 4) -/
#guard_msgs (error) in
design_decision library/design/indented "Indented"
    reason "Text"

/-- error: bad indentation: start a new line here and indent it by 2 spaces -/
#guard_msgs (error) in
design_decision library/design/joined "Joined" reason "Text"

/-- error: bad indentation: indent a continuation line by at least 3 spaces (it has 2) -/
#guard_msgs (error) in
design_decision library/design/continued "Continued"
  reason
  "Text"

requirement rfc6749/code/not-recommended
  "A level of two words that starts with NOT"
  section "1"
  level NOT
    RECOMMENDED
  subject unspecified
  when "Always"
  quote "Text"
  verified no

register_requirement_ids library/loan/registered-only

design_decision library/design/registered "Relates a registered ID"
  reason "The ID has no declaration yet"
  relates library/loan/registered-only rfc6749/code/reuse-denied

run_cmd do
  let env ← getEnv
  expectEq ((Env.requirementOf env "rfc6749/code/not-recommended").map (·.level))
    (some .notRecommended)
  expectEq (Env.requirementMandatory env "rfc6749/code/not-recommended") (some false)
  expectEq ((Env.designDecisionOf env "library/design/registered").map (·.relates))
    (some ["library/loan/registered-only", "rfc6749/code/reuse-denied"])

run_cmd do
  for (level, i) in Level.all.zipIdx do
    let id := s!"rfc6749/level/word{i}"
    let text := "\n".intercalate
      [s!"requirement {id}", "  \"Level word\"", "  section \"1\"", s!"  level {level.word}",
        "  subject unspecified", "  when \"Always\"", "  quote \"Text\"", "  verified no"]
    let .ok stx := Parser.runParserCategory (← getEnv) `command text
      | throwError "cannot parse the level {level.word}"
    withTheReader Elab.Command.Context (fun c => { c with fileMap := text.toFileMap }) <|
      Elab.Command.elabCommand stx
    expectEq ((Env.requirementOf (← getEnv) id).map (·.level)) (some level)
