import Saniwa.Syntax

identifier CardNumber

identifier Stamp

external stampOf (card : CardNumber) : Stamp [catalogue/default]
  "Computes the stamp of a card"

rule usualStamp : Stamp
  "Returns the stamp of the usual card"
  stampOf("c-1")

const directStamp : Stamp [catalogue/default]
  stampOf("c-1")

const indirectStamp : Stamp [catalogue/default]
  usualStamp()

choices stampChoices : Set Stamp
  {stampOf("c-1")}

state
  latest : Stamp = stampOf("c-1")

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
