import Saniwa.Syntax

rule catalogued (flag : Bool) : Bool
  "Returns the flag"
  flag [loan/shelf]

basis loan/shelf
  "Only a book on the shelf can be lent"
  applies library-catalog/loan/child library/loan/shelf
  decision library/design/catalog

design_decision library/design/catalog "Keep one catalog"
  reason "The library has one building"
  relates library-catalog/loan/child

requirement library-catalog/loan/child
  "A book on loan cannot be lent again"
  section "2"
  level none
  under library-catalog/loan/parent
  subject Librarian
  when "A member asks for a book"
  quote "refuse a book that is on loan"
  verified yes

requirement library-catalog/loan/parent
  "The librarian checks the catalog"
  section "2"
  level SHALL
  subject Librarian
  when "A member asks for a book"
  quote "The librarian SHALL:"
  verified yes

document library-catalog
  "Catalog rules of the town library"
  version "1"
  date "2024-01-01"
  status standard
  url "https://example.org/library/catalog"
  keywords "1" "The key words are to be read as in RFC 2119"

actor Librarian "Librarian"
