import Saniwa.Syntax

action borrow
  "A reader borrows a copy"
  pick copy in keys(copies)
  pick reader in readers
  run lend(copy, reader)

invariant listed [catalogue/lending]
  for all id in keys(copies):
    id in copies

transition lend (copy : CopyId) (reader : ReaderId)
  let found = copies[copy]
  require isAvailable(found.state)
  copies[copy] := found with state : Borrowed(reader)
  latest := Some(copy)

rule isAvailable (current : CopyState) : Bool [catalogue/lending]
  "Reports whether the copy is on the shelf"
  match current
    Available => true
    Borrowed(_) => false

rule markWorn (label : Label) : Label
  "Marks a label as worn"
  label with condition : Worn

rule isWorn (label : Label) : Bool
  "Reports whether the label is worn"
  label.condition = Worn

rule onShelf (reader : ReaderId) : Copy or LoanError
  "Returns a loan error"
  error Missing

rule isFirst (label : Label) : Bool
  "Reports whether the label has the first shelf code"
  label.shelf = firstShelf

rule isStaff (reader : ReaderId) : Bool
  "Reports whether the reader is the staff account"
  reader = "staff"

rule lentToStaff (current : CopyState) : Bool
  "Reports whether the staff account has the copy"
  match current
    Available => false
    Borrowed(holder) => holder = staff

rule startsWorn (label : Label) : Bool
  "Compares a label with a field of a constant"
  label.condition = blankLabel.condition

rule isWornHold (hold : Hold) (current : CopyState) : Bool
  "Builds values of a union"
  hold = Held(Worn) and current = Borrowed("staff")

rule echo (staff : ReaderId) : ReaderId
  "Returns the parameter that is named like a constant"
  staff

event Marked { copy : CopyId, condition : Condition } from mark

rule mark (copy : CopyId) : Marked
  "Records that a copy is worn"
  Marked { copy : copy, condition : Worn }

history Marked

on Marked (marked)
  closed := marked.condition = Worn
  unchanged copies, readers, latest, current, hold, waiting

transition close (copy : CopyId)
  let marked = mark(copy)
  apply marked

rule heldBy (current : CopyState) (reader : ReaderId) : Bool
  "Binds a holder that is named like a constant in one case only"
  match current
    Borrowed(staff) => staff = reader
    Available => reader = staff

rule heldByStaff (holder : Option ReaderId) (reader : ReaderId) : Bool
  "Uses a constant next to a local variable with the same name"
  (holder is Some(staff) where staff = reader) and reader = staff

rule heldByAny (holders : Set ReaderId) (reader : ReaderId) : Bool
  "Binds a quantified name that is named like a constant"
  (for some staff in holders: staff = reader) and reader = staff

rule lentAs (current : CopyState) (reader : ReaderId) : Bool
  "Binds the value of a case that is named like a constant"
  (current is Borrowed(staff) where staff = reader) and reader = staff

rule steady (condition : Condition where condition = Good) : Bool
  "Needs a good copy"
  true

rule steadyUsual : Bool
  "Passes a constant"
  steady(usual)

rule steadyChoice : Bool
  "Passes a set of candidates"
  steady(usualChoice)

rule steadyField : Bool
  "Passes a field of a constant"
  steady(blankLabel.condition)

claim "The first shelf code marks the first label"
  premise tag.shelf = firstShelf
  conclusion isFirst(tag)
  proof pending

claim "A worn label is worn"
  premise true
  conclusion isWorn(markWorn(tag))
  proof pending

state
  copies : Map CopyId Copy = {}
  readers : Set ReaderId = {}
  latest : Option CopyId = None
  closed : Bool = false
  current : Label = Label { shelf : "abc", condition : Good, remark : None }
  hold : Hold = Held(Worn)
  waiting : Map CopyId (Set (Option ReaderId)) = {}

record Copy
  state : CopyState
  label : Label
  tags : Set (Option ShelfCode)
  index : Map ReaderId (Set CopyId)
  visits : Int
  lost : Bool
  note : Option Remark
  wait : Duration
  page : HomePage
  nested : Option (Set (Option Condition))

record Label
  shelf : ShelfCode
  condition : Condition
  remark : Option Remark

enum LoanError
  Missing
  Closed

union CopyState
  Available
  Borrowed(ReaderId)

union Hold
  Held(Condition)
  Free

union Place
  Shelved(ShelfCode)
  Returned

enum Condition
  Good
  Worn

text ShelfCode [catalogue/shelf-code]
  charset unreserved
  length 3..8

text Remark

text Glyphs [catalogue/line]
  charset text
  length 2..2

text HomePage [catalogue/home-page]
  uri

text Token [catalogue/token]
  charset base64url
  length 4..4

text Ascii [catalogue/ascii]
  charset ascii

text Line [catalogue/line]
  charset text

text Lines [catalogue/lines]
  charset multilineText

identifier CopyId

identifier ReaderId [catalogue/reader]

duration Duration [catalogue/duration]

const aliasShelf : ShelfCode [catalogue/default]
  firstShelf

const usual : Condition [catalogue/default]
  Good

const firstShelf : ShelfCode [catalogue/default]
  "A-1"

const noShelf : ShelfCode [catalogue/default]
  ""

const blankLabel : Label [catalogue/default]
  Label { shelf : firstShelf, condition : Good, remark : Some("new copy") }

const blankShelf : ShelfCode [catalogue/default]
  blankLabel.shelf

const staff : ReaderId [catalogue/default]
  "staff"

choices usualChoice : Condition
  usual

choices shelfChoices : Option ShelfCode
  Some("B_2~x.y")

choices labelChoices : Label [catalogue/default]
  markWorn(blankLabel)

basis catalogue/lending
  "A copy is lent to one reader"
  decision catalogue/design/lending

basis catalogue/shelf-code
  "A shelf code is short"
  decision catalogue/design/format

basis catalogue/home-page
  "A home page is a URI"
  decision catalogue/design/format

basis catalogue/token
  "A token has four characters"
  decision catalogue/design/format

basis catalogue/ascii
  "Plain characters"
  decision catalogue/design/format

basis catalogue/line
  "One line"
  decision catalogue/design/format

basis catalogue/lines
  "Several lines"
  decision catalogue/design/format

basis catalogue/reader
  "A reader has an identifier"
  decision catalogue/design/format

basis catalogue/duration
  "A duration is counted in seconds"
  decision catalogue/design/format

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
