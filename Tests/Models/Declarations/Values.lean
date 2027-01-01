import Saniwa.Syntax

identifier ReaderId

const staff : ReaderId [catalogue/default]
  "staff"

choices desk : Option ReaderId
  Some("desk")

state
  readers : Set ReaderId = {}

rule isStaff (reader : ReaderId) : Bool
  "Compares with a constant"
  reader = staff

rule isGuest (reader : ReaderId) : Bool
  "Compares with a string"
  reader = "guest"

rule isDesk (reader : Option ReaderId) : Bool
  "Compares with a set of candidates"
  reader = desk

rule callsStaff (reader : ReaderId) : Bool
  "Calls a rule that reads a constant"
  isStaff(reader)

action leave
  "The staff account leaves"
  require staff in readers
  readers := readers

action visit
  "A guest visits"
  require "guest" in readers
  readers := readers

invariant staffKnown [catalogue/default]
  staff in readers implies true

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
