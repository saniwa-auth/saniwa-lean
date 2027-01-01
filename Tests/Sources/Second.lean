import Saniwa.Syntax

actor Reader "Reader"

document shared-rules "Shared rules"
  version "1"
  date "2024-01-01"
  status standard
  url "https://example.org/shared"
  keywords none

requirement shared-rules/loan/card
  "A reader shows a card"
  section "1"
  level none
  subject Reader
  when "A reader asks for a book"
  quote "The reader shows a card"
  verified yes

design_decision library/shared/card "One card for each reader"
  reason "A card identifies a reader"
