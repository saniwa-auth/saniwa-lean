import Saniwa.Syntax

identifier ReaderId

identifier CardNumber

identifier Stamp

union CardError
  Unreadable
  Expired

union EntryError
  Rejected

record Holder
  reader : ReaderId
  number : CardNumber

state
  cards : Map ReaderId CardNumber = {}
  visitors : Set ReaderId = {}
  stamps : Map ReaderId Stamp = {}

rule matchesCard (reader : ReaderId) (card : CardNumber) : Bool [catalogue/default]
  "Reports whether the card belongs to the reader"
  match readCard(card)
    ok(holder) => holder.reader = reader
    error(failure) => false

rule admitsCard (reader : ReaderId) (card : CardNumber) : Bool
  "Reports whether the desk accepts the card"
  matchesCard(reader, card)

rule complaint (card : CardNumber) : Int
  "Numbers the reason why a card cannot be read"
  match readCard(card)
    ok(holder) => 0
    Unreadable => 1
    Expired => 2

rule stamped (card : CardNumber) (stamp : Stamp where stamp = stampOf(card)) : Stamp
  "Returns a stamp that matches its card"
  stamp

rule checkedStamp (card : CardNumber) (stamp : Stamp) : Stamp or EntryError
  "Returns the stamp after a check"
  require stamp = stampOf(card)
    else Rejected [catalogue/default]
  ok (stamped(card, stamp))

rule borrowedBefore (reader : ReaderId) (card : CardNumber) : Bool
  "Reports whether the reader held the card before"
  card in earlierCards(reader) or previousCard(reader) = Some(card)

rule stampedFor (reader : ReaderId) (card : CardNumber) (stamp : Stamp) : Bool
  "Calls two functions in the reverse order of their names"
  stampOf(card) = stamp and matchesCard(reader, card)

event Entered {reader : ReaderId, card : CardNumber} from enter

rule enter (reader : ReaderId) (card : CardNumber) : Entered or EntryError
  "Records the entry of a reader"
  require admitsCard(reader, card)
    else Rejected [catalogue/default]
  ok (Entered { reader : reader, card : card })

rule readerOf (entry : Entered) : ReaderId
  "Returns the reader of an entry"
  entry.reader

history Entered

on Entered(entry)
  stamps[entry.reader] := stampOf(entry.card)
  visitors += entry.reader
  unchanged cards

transition register (reader : ReaderId)
  match newCard(reader)
    ok number => cards[reader] := number
    Unreadable => disabled
    Expired => disabled

transition walkIn (reader : ReaderId) (card : CardNumber)
  match enter(reader, card)
    ok entry => apply entry
    Rejected => disabled

transition greet (reader : ReaderId) (card : CardNumber)
  match enter(reader, card)
    ok entry => visitors += entry.reader
      also(entry)
    Rejected => disabled

transition greetAndKeep (reader : ReaderId) (card : CardNumber)
  run greet(reader, card) also (entry) {
    cards[entry.reader] := entry.card }

attacker action walkUp
  "An attacker shows the card of another reader"
  pick reader in keys(cards)
  pick owner in keys(cards)
  run walkIn(reader, cards[owner])

invariant distinctCards [catalogue/default]
  for all a in keys(cards), b in keys(cards) : cards[a] = cards[b] implies a = b

invariant enteredReadersVisited [catalogue/default]
  for all entry in happened(Entered) : readerOf(entry) in visitors

invariant cardsStayReadable [catalogue/default]
  for all reader in keys(cards) : matchesCard(reader, cards[reader])

claim "An accepted card belongs to the reader"
  premise admitsCard(reader, card)
  conclusion matchesCard(reader, card)
  proof external

claim "A card that cannot be read is not accepted"
  premise readCard(card) is error
  conclusion not admitsCard(reader, card)
  proof external

claim "An entry was made with the card of its reader"
  premise true
  conclusion matchesCard(readerOf(entry), entry.card)
  proof external

claim "A card of another reader does not open the door"
  premise not matchesCard(reader, card)
  conclusion walkIn(reader, card) is disabled
  proof external

claim "A card of another reader is not greeted"
  premise not matchesCard(reader, card)
  conclusion greet(reader, card) is disabled
  proof pending

external readCard (card : CardNumber) : Holder or CardError [catalogue/default]
  "Splits a card number into the reader and the number"

external stampOf (card : CardNumber) : Stamp [catalogue/default]
  "Computes the stamp of a card"

external newCard (reader : ReaderId) : CardNumber or CardError [catalogue/default]
  "Chooses the card of a reader"

external earlierCards (reader : ReaderId) : Set CardNumber [catalogue/default]
  "Lists the earlier cards of a reader"

external previousCard (reader : ReaderId) : Option CardNumber [catalogue/default]
  "Finds the previous card of a reader"

basis catalogue/default
  "The card catalogue"
  applies library/loan/standing
