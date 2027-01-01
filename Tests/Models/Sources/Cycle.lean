import Saniwa.Syntax

document library-cycle "Circular rules"
  version "1"
  date "2024-01-01"
  status draft
  url "https://example.org/library/cycle"
  keywords none

requirement library-cycle/loan/first
  "First"
  section "1"
  level none
  under library-cycle/loan/second
  subject unspecified
  when "Always"
  quote "Text"
  verified no

requirement library-cycle/loan/second
  "Second"
  section "1"
  level none
  under library-cycle/loan/first
  subject unspecified
  when "Always"
  quote "Text"
  verified no

requirement library-cycle/loan/self
  "Its own parent"
  section "1"
  level none
  under library-cycle/loan/self
  subject unspecified
  when "Always"
  quote "Text"
  verified no

requirement library-cycle/loan/below
  "Below a circle"
  section "1"
  level none
  under library-cycle/loan/first
  subject unspecified
  when "Always"
  quote "Text"
  verified no
