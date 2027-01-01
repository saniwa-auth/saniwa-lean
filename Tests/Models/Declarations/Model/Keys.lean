import Saniwa.Syntax

identifier ReaderId

union Holder
  Reader(ReaderId)
  Shelf(Int)
  Nobody

record Pair
  reader : ReaderId
  number : Int

const staff : ReaderId [model/keys]
  "staff"

const first : Pair [model/keys]
  Pair { reader : staff, number : 0 }

const holders : Map Holder Int [model/keys]
  {Reader(staff) => 1, Reader("ann") => 2, Shelf(1) => 3, Shelf(2) => 4, Nobody => 5}

const options : Map (Option Int) Int [model/keys]
  {None => 0, Some(1) => 1, Some(2) => 2}

const sets : Map (Set Int) Int [model/keys]
  {{1} => 1, {1, 2} => 2, {} => 3}

const pairs : Map Pair Int [model/keys]
  {first => 1, Pair { reader : "ann", number : 0 } => 2, Pair { reader : staff, number : 1 } => 3}

const fields : Map ReaderId Int [model/keys]
  {first.reader => 1, "ann" => 2}

const changed : Map Pair Int [model/keys]
  {first with number : 1 => 1, first => 2}

const maps : Map (Map Int Int) Int [model/keys]
  {{1 => 1} => 1, {1 => 2} => 2, {2 => 1} => 3, {} => 4}

const durations : Map Duration Int [model/keys]
  {Duration(1) => 1, Duration(2) => 2}

const flags : Map Bool Int [model/keys]
  {true => 1, false => 2}

duration Duration [model/keys]

rule paired (reader : ReaderId) : Map Pair Int
  "Gives two keys that differ in one field"
  {Pair { reader : reader, number : 1 } => 1, Pair { reader : reader, number : 2 } => 2}

rule single (reader : ReaderId) : Map ReaderId Int
  "Gives one key"
  {reader => 1}

basis model/keys
  "The catalogue starts with fixed values"
  decision model/decision

design_decision model/decision
  "Fixed values"
  reason "The examples need values"
