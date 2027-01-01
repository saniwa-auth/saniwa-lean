import Saniwa.Syntax

document library-rules "Lending rules of the town library"
  version "2"
  date "2024-02-29"
  status draft
  url "https://example.org/library/rules"
  keywords none

requirement library-rules/loan/shelf
  "Only a book on the shelf can be lent"
  section "3"
  level none
  subject unspecified
  when "A member asks for a book"
  quote "A book can be lent while it is on the shelf"
  verified yes
