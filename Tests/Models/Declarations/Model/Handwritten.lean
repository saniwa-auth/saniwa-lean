import Saniwa.Syntax
import Tests.Library

rule isOnShelf (book : Book) : Bool
  "Reports whether the copy is on the shelf"
  match book.state
    OnShelf => true
    Lent(_) => false

rule dueBy (now : Int) : Int
  "Reads a handwritten constant"
  now + loanPeriod

rule standing (member : MemberId) : Bool
  "Calls a handwritten function"
  inGoodStanding(member)

transition forget
  books := {}

action clear
  "Clears the catalogue"
  run forget()

invariant nothingLost [model/lost]
  for all book in lost: book in lost

claim "A lost copy stays lost"
  premise true
  conclusion for all book in lost: book in lost
  proof pending

basis model/lost
  "A lost copy stays lost"
  decision library/design/one-loan-per-book
