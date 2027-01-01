import Saniwa.Syntax

identifier CardNumber

identifier Stamp

external stampOf (card : CardNumber) : Stamp [catalogue/default]
  "Computes the stamp of a card"

rule tooMany (card : CardNumber) : Stamp
  "Passes two arguments"
  stampOf(card, card)

rule wrongArgument (stamp : Stamp) : Stamp
  "Passes a stamp"
  stampOf(stamp)

rule wrongResult (card : CardNumber) : Bool
  "Uses the stamp as a truth value"
  stampOf(card)

rule bare (card : CardNumber) : Stamp
  "Writes the function without an argument"
  stampOf

external indented (card : CardNumber) : Stamp [catalogue/default]
    "Starts too far to the right"

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
