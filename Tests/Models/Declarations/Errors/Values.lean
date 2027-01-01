import Saniwa.Syntax

identifier ReaderId

text Shelf [catalogue/default]
  charset unreserved
  length 3..8

enum Condition
  Good
  Worn

rule stable (condition : Condition where condition = Good) : Bool
  "Needs a good copy"
  true

state
  readers : Set ReaderId = {}

const unbased : ReaderId
  "staff"

const reading : Bool [catalogue/default]
  readers = readers

const guarded : Bool [catalogue/default]
  stable(Good)

const wrong : Shelf [catalogue/default]
  Good

const spaced : Shelf [catalogue/default]
  "a b c"

const short : Shelf [catalogue/default]
  "ab"

const number : Bool [catalogue/default]
  "true"

const untyped : Bool [catalogue/default]
  "a" = "a"

const loop : Bool [catalogue/default]
  loop

const afterBroken : Shelf [catalogue/default]
  short

rule written (reader : ReaderId) : Bool
  "Compares a string before its type is known"
  "x" = reader

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
