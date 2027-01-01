import Saniwa.Syntax

identifier CardNumber

identifier Stamp

external stampOf (card : CardNumber) : Stamp [card/stamp]
  "Computes the stamp of a card"

event Stamped {card : CardNumber, stamp : Stamp} from stampCard

rule stampCard (card : CardNumber) : Stamped
  "Stamps a card"
  Stamped { card : card, stamp : stampOf(card) }

basis card/stamp
  "Stamps"
  applies library/loan/standing
