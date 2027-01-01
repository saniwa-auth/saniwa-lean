import Saniwa.Syntax

document library/parse "A slash in a document ID"
  version "1"
  date "2024-01-01"
  status draft
  url "https://example.org/library/parse"
  keywords none

requirement library-parse/loan/level
  "An unknown level"
  section "1"
  level MIGHT
  subject unspecified
  when "Always"
  quote "Text"
  verified no

requirement library-parse/loan/next
  "The next declaration is still read"
  section "1"
  level none
  subject unspecified
  when "Always"
  quote "Text"
  verified no
