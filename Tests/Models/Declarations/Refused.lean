import Saniwa.Syntax

identifier ReaderId

const turnLimit : Int [catalogue/default]
  3

state
  readers : Set ReaderId = {}
  quota : Map ReaderId Int = {}
  turns : Int = 0

rule inSet (reader : ReaderId) : Bool
  "Uses a string in a set"
  reader in {"ann"}

rule inMap (map : Map ReaderId Int) (reader : ReaderId) : Bool
  "Uses a map literal"
  map = {reader => 1}

rule below (count : Int) : Bool
  "Uses a constant"
  count < turnLimit

rule plain (count : Int) : Bool
  "Uses only numbers that the output can express"
  count <= 600 + seconds(Duration(1))

action clear
  "Writes a map literal"
  quota := {}

action reset
  "Writes a number and an empty set"
  turns := 0
  readers := {}

invariant bounded [catalogue/default]
  turns <= turnLimit

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
