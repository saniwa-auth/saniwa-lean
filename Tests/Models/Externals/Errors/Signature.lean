import Saniwa.Syntax

identifier CardNumber

event Entered {card : CardNumber} from enter

rule enter (card : CardNumber) : Entered
  "Records an entry"
  Entered { card : card }

state
  clock : Int = 0

external unnamed : CardNumber [catalogue/default]
  "Takes no parameter"

external unmarked (card : CardNumber) : CardNumber
  "Has no basis"

external untitled (card : CardNumber) : CardNumber [catalogue/default]

external conditioned (card : CardNumber where card = card) : Bool [catalogue/default]
  "Has a condition"

external entryOf (card : CardNumber) : Entered [catalogue/default]
  "Returns an event"

external entriesOf (entries : Set Entered) : Bool [catalogue/default]
  "Takes an event"

external snapshot (world : World) : Bool [catalogue/default]
  "Reads the state"

external numbered (card : CardNumber) : Bool or Int [catalogue/default]
  "Fails with a number"

external emptied (card : CardNumber) : Bool or World [catalogue/default]
  "Fails with the state"

external compared (card : CardNumber) : Bool or Incomparable [catalogue/default]
  "Fails with a type that cannot be compared"

external missing (card : Barcode) : Bool [catalogue/default]
  "Names an undefined type"

external repeated (card : CardNumber) (card : CardNumber) : Bool [catalogue/default]
  "Repeats a parameter"

rule usesBroken (card : CardNumber) : Bool
  "Calls a function that has an error"
  conditioned(card)

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
