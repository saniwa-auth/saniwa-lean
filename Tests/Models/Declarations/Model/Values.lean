import Saniwa.Syntax

identifier ReaderId

text HomePage [model/values]
  uri

text Code [model/values]
  length 0..9007199254740992

record Pair
  reader : ReaderId
  number : Int

const staff : ReaderId [model/values]
  "staff"

const first : Pair [model/values]
  Pair { reader : "", number : 0 }

const library : HomePage [model/values]
  "https://example.org/library"

const named : Map ReaderId Int [model/values]
  {"staff" => 1, staff => 2}

const sets : Map (Set Int) Int [model/values]
  {{1, 2} => 1, {2, 1} => 2}

const records : Map Pair Int [model/values]
  {first => 1, Pair { reader : "", number : 0 } => 2}

const computed : Map Int Int [model/values]
  {double(1) => 1, 2 => 2}

rule double (number : Int) : Int
  "Doubles a number"
  number + number

rule table (first_ : ReaderId) (second : ReaderId) : Map ReaderId Int
  "Builds a table of two readers"
  {first_ => 1, second => 2}

rule waits (time : Duration) : Int
  "Names the duration type without declaring it"
  seconds(time)

rule later (now : Int) : Int
  "Uses a duration without naming its type"
  now + Duration(1) + seconds(Duration(2))

rule isHome (page : HomePage) : Bool
  "Compares with a string of a URI type"
  page = "https://example.org"

event Noted { reader : ReaderId } from note

rule note (found : Map ReaderId Noted) (reader : ReaderId) : Noted
  "Returns a noted reader"
  found[reader]

basis model/values
  "The catalogue starts with fixed values"
  decision model/decision

design_decision model/decision
  "Fixed values"
  reason "The examples need values"
