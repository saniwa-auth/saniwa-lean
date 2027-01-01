import Saniwa.Syntax

identifier ReaderId

text ShelfCode [catalogue/default]
  charset unreserved
  length 3..8

const repeated : Map ReaderId Int [catalogue/default]
  {"ann" => 1, "ann" => 2}

const spaced : Set ShelfCode [catalogue/default]
  {"abc", "a b c"}

const shortKey : Map ShelfCode Int [catalogue/default]
  {"ab" => 1}

const numbers : Set Int [catalogue/default]
  {"1"}

const unknown : Bool [catalogue/default]
  "a" in {"b"}

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
