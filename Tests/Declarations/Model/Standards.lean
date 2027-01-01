import Saniwa.Syntax

actor Desk "Lending desk"

actor Reader "Library reader"

document library-rules
  "Lending rules of the town library"
  version "2"
  date "2024-02-29"
  status standard
  url "https://example.org/library/rules"
  keywords "1" "The words MUST and MAY have the meanings of RFC 2119"

document library-notes
  "Notes of the town library"
  version "draft 1"
  date "2024-03-01"
  status draft
  url "https://example.org/library/notes"
  keywords none

requirement library-rules/loan
  "Check each loan"
  section "2"
  level MUST
  subject Desk
  when "A reader borrows a copy"
  quote "The desk MUST check each loan"
  verified yes

requirement library-rules/loan/shelf
  "Lend a copy that is on the shelf"
  section "2.1"
  level none
  under library-rules/loan
  subject Reader
  when "A reader takes a copy"
  quote "the copy is on the shelf"
  verified yes

requirement library-notes/hours
  "State the opening hours"
  section "1"
  level none
  subject unspecified
  when "A reader asks for the hours"
  quote "The desk is open on weekdays"
  verified no

design_decision catalogue/one-holder
  "A copy has one holder"
  reason "One reader can hold a copy at a time"
  relates library-rules/loan library-rules/loan/shelf

design_decision catalogue/values
  "Fixed values of the catalogue"
  reason "The examples need small values"

identifier ReaderId
