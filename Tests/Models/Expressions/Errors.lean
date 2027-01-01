import Saniwa.Syntax

rule tooLarge (now : Int) : Int
  "Adds a number that is too large"
  now + 9007199254740992

rule tooLargeDuration (now : Int) : Duration
  "Builds a duration that is too large"
  Duration(9007199254740992)

rule computedDuration (number : Int) : Duration
  "Builds a duration from a computed number"
  Duration(number)

rule secondsOfNumber (number : Int) : Int
  "Reads the seconds of a number"
  seconds(number)

rule seconds (number : Int) : Int
  "Takes a provided name"
  number

rule noType (flag : Bool) : Bool
  "Compares two collections of an unknown type"
  {} = {}

rule setAsNumber (number : Int) : Int
  "Writes a set where a number is needed"
  {number}

rule mapAsSet (member : MemberId) : Set MemberId
  "Writes a map where a set is needed"
  {member => member}

rule setAsMap (member : MemberId) : Map MemberId Int
  "Writes a set where a map is needed"
  {member}

rule wrongElement (member : MemberId) : Set BookId
  "Writes an element of another type"
  {member}

rule duplicateKey (member : MemberId) : Map MemberId Int
  "Writes a key twice"
  {member => 1, (member) => 2}

rule duplicateNumber (member : MemberId) : Map Int MemberId
  "Writes a number key twice"
  {1 => member, 2 => member, (1 [errors/part]) => member}

rule noSuchCase (book : Book) : Bool
  "Tests a case that does not exist"
  book.state is Gone(found) where true

rule caseWithoutValue (book : Book) : Bool
  "Binds a case that carries no value"
  book.state is OnShelf(found) where true

rule notSome (book : Book) : Bool
  "Names another case of an Option"
  book.reservedFor is Holder(found) where true

rule notBoolean (number : Int) : Bool
  "Joins a number with or"
  number or true

rule notNumber (member : MemberId) : Bool
  "Orders two members"
  member <= member

rule numberRange (number : Int) : Bool
  "Ranges over a number"
  for some item in number: true

rule missingFailure (ticket : Ticket) : Int
  "Leaves out a failure case"
  match parseMark(ticket)
    ok(_) => 0
    Unreadable => 1

rule unknownFailure (ticket : Ticket) : Int
  "Names a failure case that does not exist"
  match parseMark(ticket)
    ok(_) => 0
    Gone => 1

rule mixedForms (ticket : Ticket) : Int
  "Mixes the two forms"
  match parseMark(ticket)
    ok(_) => 0
    error(_) => 1
    Unreadable => 2

rule casesOfRecord (ticket : Ticket) : Int
  "Splits a failure that has no cases"
  match scanShelf(ticket)
    ok(_) => 0
    NotFound => 1

rule clashing (ticket : Ticket) : Int
  "Matches a failure type with a case named error"
  match checkClashing(ticket)
    ok(_) => 0
    error(_) => 1

transition missingInTransition (ticket : Ticket)
  match parseMark(ticket)
    ok book => disabled
    Unreadable => disabled

rule partMark (flag : Bool) : Bool
  "Marks a part without a basis"
  (flag [errors/absent]) or flag

rule usedByPart (flag : Bool) : Bool
  "Uses a basis on a part only"
  (flag [errors/part]) or flag

basis errors/part
  "A loan has a due date"
  applies library/loan/due
