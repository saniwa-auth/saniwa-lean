import Saniwa.Syntax

rule some_ (number : Int) : Lifetime
  "Uses a case named Some"
  Some(number)

rule keyed (number : Int) : Lifetime
  "Uses a case named keys"
  keys(number)

rule placed (number : Int) : Lifetime
  "Uses a case named put"
  put(number)

rule occurred (number : Int) : Lifetime
  "Uses a case named happened"
  happened(number)

rule timed (number : Int) : Lifetime
  "Uses a case named Duration"
  Duration(number)

rule counted (number : Int) : Lifetime
  "Uses a case named seconds"
  seconds(number)

rule wrapped (number : Int) : Option Lifetime
  "Wraps a case in an Option"
  Some(Duration(number))

rule later (now : Int) : Int
  "Keeps the provided duration where no case applies"
  now + Duration(600) + seconds(Duration(1))

rule unwrapped (lifetime : Lifetime) : Int
  "Reads the value of each case"
  match lifetime
    Some(a) => a
    keys(b) => b
    put(c) => c
    happened(d) => d
    Duration(e) => e
    seconds(f) => f

const usual : Lifetime [catalogue/default]
  Duration(5)

union Lifetime
  Some(Int)
  keys(Int)
  put(Int)
  happened(Int)
  Duration(Int)
  seconds(Int)

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
