import Saniwa.Syntax

identifier ReaderId

text ShelfCode [catalogue/default]
  charset unreserved
  length 3..8

union CopyState
  Available
  Borrowed(ReaderId)

const turnLimit : Int [catalogue/default]
  3

const longWait : Duration [catalogue/default]
  Duration(600)

const noWait : Duration [catalogue/default]
  Duration(0)

const knownReaders : Set ReaderId [catalogue/default]
  {"ann", staff}

const staff : ReaderId [catalogue/default]
  "staff"

const noReaders : Set ReaderId [catalogue/default]
  {}

const quotas : Map ReaderId Int [catalogue/default]
  {"ann" => 2, staff => turnLimit}

const noQuotas : Map ReaderId Int [catalogue/default]
  {}

const shelves : Map ShelfCode (Set (Option ReaderId)) [catalogue/default]
  {"A-1" => {Some("ann"), None}}

const copies : Set CopyState [catalogue/default]
  {Available, Borrowed("ann")}

choices waits : Set Duration
  {Duration(1), longWait}

choices candidates : Set (Option ReaderId)
  {None, Some("ann")}

state
  quota : Map ReaderId Int = {"ann" => 2}
  readers : Set ReaderId = {"ann", staff}
  visitors : Set ReaderId = {}
  lookup : Map ReaderId Int = {}
  turns : Int = turnLimit
  waiting : Duration = Duration(600)
  current : CopyState = Borrowed("ann")

rule isKnown (reader : ReaderId) : Bool
  "Compares with a set of strings"
  reader in {"ann", "bob"}

rule isStaff (reader : ReaderId) : Bool
  "Compares a string on the left side"
  "staff" = reader

rule isNamedStaff (reader : ReaderId) : Bool
  "Compares a string on the right side"
  reader = ("staff")

rule hasStaff (readers_ : Set ReaderId) : Bool
  "Tests membership of a string"
  "staff" in readers_

action leave
  "A known reader leaves"
  pick reader in candidates
  require reader is Some(left) where left in readers
  readers := readers

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
