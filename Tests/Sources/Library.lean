import Saniwa.Syntax

actor Desk "Loan desk"

document library-rules "Lending rules of the town library"
  version "2"
  date "2024-02-29"
  status draft
  url "https://example.org/library/rules"
  keywords "1" "The words MUST and MAY have the meanings of RFC 2119"

requirement library-rules/loan/shelf
  "Only a book on the shelf can be lent"
  section "3"
  level none
  subject unspecified
  when "A member asks for a book"
  quote "A book can be lent while it is on the shelf"
  verified yes

requirement library-rules/loan/check
  "The desk checks a loan request"
  section "4"
  level MUST
  subject Desk
  when "A member asks for a book"
  quote "The desk MUST:"
  verified yes

requirement library-rules/loan/check/renewal
  "The desk may renew an open loan"
  section "4"
  level MAY
  under library-rules/loan/check
  subject Desk
  when "A member asks for a book"
  quote "The desk MAY renew an open loan"
  verified yes

requirement library-rules/loan/check/renewal/reminder
  "Name the new date"
  section "4"
  level none
  under library-rules/loan/check/renewal
  subject unspecified
  when "A member asks for a book"
  quote "name the new date"
  verified no

requirement library-rules/loan/check/card
  "Check the card"
  section "4"
  level none
  under library-rules/loan/check
  subject Desk
  when "A member asks for a book"
  quote "check the card"
  verified yes

requirement library-rules/loan/check/card/photo
  "Compare the photo on the card"
  section "4"
  level none
  under library-rules/loan/check/card
  subject unspecified
  when "A member asks for a book"
  quote "compare the photo"
  verified yes

document library-notes "Notes of the town library"
  version "1"
  date "2024-03-01"
  status draft
  url "https://example.org/library/notes"
  keywords none
