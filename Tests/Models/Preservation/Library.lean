import Saniwa.Syntax

identifier BookId

identifier MemberId

identifier CardNumber

identifier ShelfMark

union Copy
  Shelved
  Borrowed(MemberId)

union CardError
  Unreadable

union LoanError
  Rejected

choices forgedCards : Set CardNumber
  {"c-forged", "c-lost"}

state
  members : Set MemberId = {}
  shelf : Map BookId Copy = {}
  marks : Map BookId ShelfMark = {}
  lastReader : Map BookId MemberId = {}

external readCard (card : CardNumber) : MemberId or CardError [preservation/library]
  "Reads the member from a card"

external markOfBook (book : BookId) : ShelfMark [preservation/library]
  "Computes the shelf mark of a book"

event Loaned {book : BookId, member : MemberId} from lend

rule cardOf (card : CardNumber) (member : MemberId) : Bool [preservation/library]
  "Reports whether the card belongs to the member"
  match readCard(card)
    ok(holder) => holder = member
    error(failure) => false

rule lend (book : BookId) (member : MemberId) (card : CardNumber) (members : Set MemberId) :
    Loaned or LoanError
  "Records a loan to a member who shows a card"
  require member in members
    else Rejected [preservation/library]
  require cardOf(card, member)
    else Rejected
  ok (Loaned { book : book, member : member })

rule holderOf (entry : Loaned) : MemberId
  "Returns the member of a loan"
  entry.member

history Loaned

on Loaned(entry)
  shelf[entry.book] := Borrowed(entry.member)
  unchanged members, marks, lastReader

transition enroll (member : MemberId)
  members += member

transition acquire (book : BookId)
  require not book in keys(shelf)
  shelf[book] := Shelved
  marks[book] := markOfBook(book)

transition borrow (book : BookId) (member : MemberId) (card : CardNumber)
  require shelf[book] = Shelved
  match lend(book, member, card, members)
    ok entry => apply entry
    Rejected => disabled

transition borrowByCard (book : BookId) (card : CardNumber)
  match readCard(card)
    ok member => run borrow(book, member, card)
    Unreadable => disabled

transition giveBack (book : BookId)
  match shelf[book]
    Borrowed member => shelf[book] := Shelved
      also(member)
    Shelved => disabled

transition giveBackAndNote (book : BookId)
  run giveBack(book) also (member) {
    lastReader[book] := member }

action join
  "A visitor becomes a member"
  generate member in newMembers
  run enroll(member)

action shelve
  "The library adds a book"
  generate book in newBooks
  run acquire(book)

action checkOut
  "A member borrows a book with a card"
  pick book in keys(shelf)
  pick card in cards
  run borrowByCard(book, card)

action checkIn
  "A member returns a book"
  pick book in keys(shelf)
  run giveBackAndNote(book)

attacker action forge
  "An attacker borrows with a card that the library did not issue"
  pick book in keys(shelf)
  pick card in forgedCards
  run borrowByCard(book, card)

choices newMembers : Set MemberId
  {"ann", "bob"}

choices newBooks : Set BookId
  {"atlas", "novel"}

choices cards : Set CardNumber
  {"c-ann", "c-bob"}

invariant lastReadersAreMembers [preservation/library]
  for all book in keys(lastReader) : lastReader[book] in members

invariant borrowersAreMembers [preservation/library]
  for all book in keys(shelf) : not (shelf[book] is Borrowed(member) where member not in members)

invariant loansWereMadeByMembers [preservation/library]
  for all entry in happened(Loaned) : holderOf(entry) in members

invariant marksMatch [preservation/library]
  for all book in keys(marks) : marks[book] = markOfBook(book)

claim "A card that cannot be read lends nothing"
  premise readCard(card) is error
  conclusion borrowByCard(book, card) is disabled
  proof external

claim "A member who returns a book is the last reader"
  premise true
  conclusion giveBackAndNote(book) is disabled
  proof pending

basis preservation/library
  "The library keeps its records consistent"
  decision preservation/design/library
