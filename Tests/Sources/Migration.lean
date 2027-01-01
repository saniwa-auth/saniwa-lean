import Tests.Support
import Tests.Vocabulary
import Tests.Ids.First
import Tests.Ids.Second

/-- error: requirement ID is registered more than once: library/shared/id -/
#guard_msgs in
design_decision library/design/early "Before the declaration"
  reason "Two modules registered the ID"
  relates library/shared/id

document library "Library rules"
  version "1"
  date "2024-01-01"
  status standard
  url "https://example.org/library"
  keywords none

requirement library/shared/id
  "Declared and registered"
  section "1"
  level none
  subject unspecified
  when "Always"
  quote "Text"
  verified yes

design_decision library/design/late "After the declaration"
  reason "The declaration is used"
  relates library/shared/id

load_model "../Models/Errors/SharedId.lean"

run_cmd do
  let env ← Lean.getEnv
  unless (Saniwa.registry env).bases.size > 0 do throwError "the basis was not recorded"
