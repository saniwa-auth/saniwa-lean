import Saniwa.Syntax
import Tests.Declarations.Model.Standards

identifier CopyId

identifier TicketId

text ShelfCode [lending/shelf-code]
  charset unreserved
  length 3..8

text HomePage [lending/home-page]
  uri

text Remark

enum Condition
  Good
  Worn

enum LoanError
  Unavailable
  Limit
  Held

union CopyState
  Available
  Borrowed(ReaderId)

union LabelError
  Unreadable
  Foreign(ShelfCode)

union Place
  Shelved(ShelfCode)
  Cart

union Slot
  Filled(Desk)
  Empty

record Desk
  isOpen : Bool
  hours : Int

record Copy
  state : CopyState
  condition : Condition
  place : Place
  visits : Int
  lost : Bool
  remark : Option Remark
  rest : Duration
  tags : Set ShelfCode
  marks : Map ReaderId Int

duration Duration [lending/duration]

const loanPeriod : Duration [lending/default]
  Duration(3)

const loanLimit : Int [lending/default]
  1

const staff : ReaderId [lending/default]
  "staff"

const homePage : HomePage [lending/default]
  ""

const spare : Copy [lending/default]
  Copy { state : Available, condition : Worn, place : Cart, visits : 2, lost : false, remark : Some("spare"), rest : Duration(1), tags : {"A-1"}, marks : {staff => 1} }

const quotas : Map ReaderId Int [lending/default]
  {"ann" => 1, staff => loanLimit}

const firstDue : Int [lending/default]
  dueDate(0)

choices shelves : Set ShelfCode
  {"A-1", "B-2"}

choices conditions : Set Condition [lending/default]
  {Good, Worn}

choices labels : Set ShelfCode
  {"A-1", "C-3"}

choices newcomers : Set ReaderId
  {"ann", "bob", staff}

choices usages : Set Int
  {0, 1}

state
  copies : Map CopyId Copy = {}
  readers : Set ReaderId = {}
  tickets : Set TicketId = {}
  clock : Int = 0
  due : Map CopyId Int = {}
  loans : Map CopyId ReaderId = {}
  refusals : Set ReaderId = {}
  flagged : Set CopyId = {}
  latest : Option CopyId = None
  desk : Desk = Desk { isOpen : true, hours : 8 }
  home : HomePage = ""

external labelOf (id : CopyId) : ShelfCode [lending/label]
  "Prints the label of a copy"

external scanLabel (code : ShelfCode) : CopyId or LabelError [lending/label]
  "Reads a label"

external precedes (first : CopyId) (second : CopyId) : Bool [lending/label]
  "Orders two copies on a shelf"

event CopyLent { copy : CopyId, reader : ReaderId, at : Int } from lend

event LendRefused { reader : ReaderId } from lend

event ReaderChecked { reader : ReaderId, at : Int } from checkReader

history CopyLent, LendRefused

group people = readers, tickets

group shelfNotes = flagged, latest

on CopyLent (lent)
  copies[lent.copy] := copies[lent.copy] with state : Borrowed(lent.reader)
  loans[lent.copy] := lent.reader
  due[lent.copy] := lent.at + loanPeriod
  unchanged people, clock, refusals, shelfNotes, desk, home

on LendRefused (refused)
  refusals += refused.reader
  unchanged copies, people, clock, due, loans, shelfNotes, desk, home

rule isAvailable (current : CopyState) : Bool [lending/shelf]
  "Reports whether the copy is on the shelf"
  match current
    Available => true
    Borrowed(_) => false

rule holderOf (current : CopyState) : Option ReaderId
  "Returns the reader who has the copy"
  match current
    Available => None
    Borrowed(reader) => Some(reader)

rule isWorn (copy : Copy) : Bool
  "Reports whether the copy is worn"
  copy.condition = Worn [lending/condition]

rule available (copy : Copy) : Copy or LoanError
  "Returns the copy if it is on the shelf"
  match copy.state
    Available => ok (copy) [lending/shelf]
    Borrowed(_) => error Unavailable

rule describe (copy : Copy) : Int
  "Matches a result as a whole"
  match available(copy)
    ok(free) => free.visits
    error(reason) => if reason = Unavailable then 1 else 2

rule severity (copy : Copy) : Int
  "Matches each failure of a result"
  match available(copy)
    ok(_) => 0
    Unavailable => 1
    Limit => 2
    Held => 3

rule lendable (copy : Copy) : Copy or LoanError
  "Refuses a worn copy"
  require not isWorn(copy)
    else Held
  require not copy.lost
    else Unavailable [lending/held]
  ok (copy)

rule dueDate (now : Int) : Int
  "Computes the due date"
  now + loanPeriod [lending/due]

rule waited (now : Int) (since : Int) (wait : Duration) : Bool
  "Compares times"
  now >= since + wait or seconds(wait) < 1 implies not now > since

rule bounded (count : Int where count >= 0 and count <= 9) (other : Int where other > count or not other < count or other = 0) : Bool
  "Takes numbers with conditions"
  count < other or count = other

rule checkReader (reader : ReaderId) (known : Set ReaderId) (now : Int) : Option ReaderChecked
  "Confirms that the reader is registered"
  if reader in known [lending/reader]
    then Some(ReaderChecked { reader : reader, at : now })
    else None

rule lend (copy : Copy) (id : CopyId) (used : Int where used >= 0 and used <= 9) (now : Int) (checked : ReaderChecked where checked.at = now) : CopyLent or LoanError records LendRefused
  "Lends a copy to a checked reader"
  require isAvailable(copy.state)
    else Unavailable
  require not copy.lost
    else Held [lending/held]
  require used < loanLimit
    else Limit [lending/limit] record LendRefused { reader : checked.reader }
  ok CopyLent { copy : id, reader : checked.reader, at : now }

rule overlapping (left : Set CopyId) (right : Set CopyId) : Bool
  "Reports whether two sets share a copy"
  for some id in left: id in right

rule wellTagged (copy : Copy) : Bool
  "Reports whether each tag is a known shelf"
  for all code in copy.tags: code in shelves

rule shadowing (left : Set CopyId) (id : CopyId) : Bool
  "Reuses one name for several variables"
  (for all id in left: for some id in left: id = id) and id in left

rule heldBy (current : CopyState) (reader : ReaderId) : Bool
  "Binds the same name in two parts"
  (current is Borrowed(holder) where holder = reader) or (holderOf(current) is Some(holder) where holder = reader)

rule table (first : CopyId) (second : CopyId) : Map CopyId Int
  "Writes two entries"
  put(put({}, first, 1), second, 2)

rule tableKeys (first : CopyId) (second : CopyId) : Set CopyId
  "Returns the keys of a table"
  keys(table(first, second))

rule quotaSum (codes : Map ReaderId Int) (reader : ReaderId) : Int
  "Adds the values under keys that can be absent"
  codes[reader] + quotas[reader] + quotas[staff]

rule isStaff (reader : ReaderId) : Bool
  "Compares with a constant and a string"
  reader = staff or reader = "ann"

rule inPair (reader : ReaderId) : Bool
  "Uses a set literal"
  reader in {"ann", staff}

rule visited (copy : Copy) : Copy
  "Counts a visit"
  copy with visits : copy.visits + 1

rule isChosen (condition : Condition) : Bool
  "Compares with a set of candidates"
  condition in conditions and (condition = Worn [lending/condition])

rule freshDesk (hours : Int) : Desk
  "Builds a desk"
  Desk { isOpen : hours > 0, hours : hours }

rule copyAt (found : Map CopyId Copy) (id : CopyId) : Copy
  "Reads a record under a key"
  found[id]

rule slotAt (found : Map CopyId Slot) (id : CopyId) : Slot
  "Reads a union under a key"
  found[id]

rule placeAt (found : Map CopyId Place) (id : CopyId) : Place
  "Reads a union with a value under a key"
  found[id]

rule stateAt (found : Map CopyId CopyState) (id : CopyId) : CopyState
  "Reads a union under a key"
  found[id]

rule conditionAt (found : Map CopyId Condition) (id : CopyId) : Condition
  "Reads an enum under a key"
  found[id]

rule remarkAt (found : Map CopyId (Option Remark)) (id : CopyId) : Option Remark
  "Reads an option under a key"
  found[id]

rule tagsAt (found : Map CopyId (Set ShelfCode)) (id : CopyId) : Set ShelfCode
  "Reads a set under a key"
  found[id]

rule marksAt (found : Map CopyId (Map ReaderId Int)) (id : CopyId) : Map ReaderId Int
  "Reads a map under a key"
  found[id]

rule restAt (found : Map CopyId Duration) (id : CopyId) : Duration
  "Reads a duration under a key"
  found[id]

rule lostAt (found : Map CopyId Bool) (id : CopyId) : Bool
  "Reads a Boolean under a key"
  found[id]

rule visitsAt (found : Map CopyId Int) (id : CopyId) : Int
  "Reads a number under a key"
  found[id]

rule codeAt (found : Map CopyId ShelfCode) (id : CopyId) : ShelfCode
  "Reads a text value under a key"
  found[id]

rule holderAt (found : Map CopyId ReaderId) (id : CopyId) : ReaderId
  "Reads an identifier under a key"
  found[id]

rule labelMatches (id : CopyId) (code : ShelfCode) : Bool
  "Compares the label of a copy"
  labelOf(id) = code

rule inOrder (first : CopyId) (second : CopyId) : Bool
  "Reports whether two copies are in shelf order"
  precedes(first, second) and not precedes(second, first)

rule labelledAs (code : ShelfCode) (id : CopyId) : Bool
  "Matches a reading as a whole"
  match scanLabel(code)
    ok(found) => found = id
    error(reason) => reason = Unreadable

rule labelProblem (code : ShelfCode) : Int
  "Matches each failure of a reading"
  match scanLabel(code)
    ok(_) => 0
    Unreadable => 1
    Foreign(other) => if other = code then 2 else 3

rule isReadable (id : CopyId) : Bool
  "Reports whether the label of a copy reads back"
  match scanLabel(labelOf(id))
    ok(found) => found = id
    error(reason) => false

transition flagScanned (code : ShelfCode)
  match scanLabel(code)
    ok found => flagged += found
    error reason => disabled

transition flagForeign (id : CopyId)
  match scanLabel(labelOf(id))
    ok found => disabled
    Unreadable => disabled
    Foreign other =>
      require not other = labelOf(id)
      flagged += id

transition enrol (reader : ReaderId)
  readers += reader
  refusals += reader
    when reader in refusals
  tickets := tickets

transition returnCopy (id : CopyId)
  let holder = loans[id]
  let copy = (copies[id] [lending/shelf])
  require holder in readers
  copies[id] := copy with state : Available
  latest := Some(id)
  also(holder)

transition relay (id : CopyId)
  require (clock >= 0 [lending/due])
  run returnCopy(id)

transition inspect (id : CopyId) (condition : Condition)
  require id in copies
  match condition
    Good => copies[id] := copies[id] with visits : copies[id].visits + 1
    Worn => flagged += id

transition reshelve (id : CopyId)
  match copies[id].state
    Available => disabled
    Borrowed reader =>
      refusals += reader
      flagged += id
        when latest is Some(seen) where seen = id

transition noteCopy (id : CopyId)
  let copy = copies[id]
  match available(copy)
    ok free => latest := Some(id)
    error reason => disabled

transition shelveCopy (id : CopyId)
  let copy = copies[id]
  match available(copy)
    ok free => flagged += id
    Unavailable, Limit, Held => disabled

transition tidy
  match latest
    Some id =>
      flagged += id
      latest := None
    None => disabled

transition checkOut (id : CopyId) (reader : ReaderId) (used : Int)
  let copy = copies[id]
  require (used >= 0 and used <= 9 [lending/limit])
  match checkReader(reader, readers, clock)
    None => disabled
    Some checked =>
      require (copy.state = Available [lending/shelf])
      match lend(copy, id, used, clock, checked)
        ok lent =>
          require id not in loans
          apply lent
        Unavailable, Held => disabled
        Limit refused =>
          apply refused

action join
  "A reader joins"
  pick reader in newcomers
  run enrol(reader)

action bringBack
  "A copy comes back"
  pick id in keys(loans)
  run returnCopy(id) also (holder) {
    require not holder = staff
    refusals += holder }
  no response "The desk answers in person"

action bringBackQuietly
  "A copy comes back through another transition"
  pick id in keys(loans)
  run relay(id)

action borrow
  "A reader borrows a copy"
  pick id in keys(copies)
  pick reader in readers
  generate ticket in tickets
  pick used in usages
  run checkOut(id, reader, used)

attacker action spoil
  "An attacker changes a copy that is not theirs"
  pick id in keys(copies)
  let copy = copies[id]
  require not copy.lost
  run inspect(id, Worn)

action closeDesk
  "The desk closes"
  let next = clock + 1
  require desk.isOpen
  desk := desk with isOpen : false
  clock := next
  copies := put(copies, "c3", spare)

action sweep
  "A noted copy is flagged"
  run tidy()

action reclaim
  "A borrowed copy is marked for follow-up"
  pick id in keys(copies)
  run reshelve(id)

action look
  "A reader looks at a copy"
  pick id in keys(copies)
  run noteCopy(id)
  no response "Looking changes nothing that the reader sees"

action shelve
  "A copy is marked as shelved"
  pick id in keys(copies)
  run shelveCopy(id)

action scan
  "The desk scans a label"
  pick code in labels
  run flagScanned(code)

action relabel
  "A copy with a foreign label is set aside"
  pick id in keys(copies)
  run flagForeign(id)

invariant flaggedAreReadable [lending/invariant]
  for all id in flagged: isReadable(id)

invariant loansAreBorrowed [lending/invariant]
  for all id in keys(loans): copies[id].state = Borrowed(loans[id])

invariant lentReadersKnown [lending/invariant]
  for all lent in happened(CopyLent): lent.reader in readers

invariant refusedAreNoted [lending/invariant]
  for all refused in happened(LendRefused): refused.reader in refusals

claim "A borrowed copy cannot be lent"
  premise not isAvailable(copy.state)
  conclusion available(copy) is error
  proof pending

claim "An unknown loan cannot be returned"
  premise id not in loans
  conclusion returnCopy(id) is disabled
  proof external

claim "A due date follows the loan"
  premise dueDate(now) = dueDate(now) and (isStaff(reader) or not isStaff(reader))
  conclusion waited(now, now, loanPeriod)
  proof pending

claim "A label that reads back names its copy"
  premise isReadable(id)
  conclusion labelledAs(labelOf(id), id)
  proof pending

claim "An unreadable label is a problem"
  premise scanLabel(code) is error
  conclusion not labelProblem(code) = 0
  proof pending

basis lending/label
  "A label names a copy"
  decision catalogue/values

basis lending/shelf-code
  "A shelf code is short"
  decision catalogue/values

basis lending/home-page
  "A home page is a URI"
  decision catalogue/values

basis lending/duration
  "A duration is counted in seconds"
  decision catalogue/values

basis lending/default
  "The catalogue starts with fixed values"
  decision catalogue/values

basis lending/shelf
  "Only a copy on the shelf can be lent"
  applies library-rules/loan/shelf

basis lending/condition
  "A worn copy stays at the desk"
  partial library-rules/loan
    because "Only the condition of the copy is checked."

basis lending/held
  "A lost copy cannot be lent"
  stricter library-rules/loan
    because "The rules do not mention lost copies."

basis lending/due
  "A loan has a due date"
  decision catalogue/one-holder

basis lending/reader
  "Only a registered reader can borrow"
  applies library-rules/loan

basis lending/limit
  "A reader has a limit on loans"
  applies library-rules/loan

basis lending/invariant
  "A copy has one holder"
  decision catalogue/one-holder
