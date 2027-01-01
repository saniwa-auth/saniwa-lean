import Saniwa.Syntax

rule timed (number : Int) : Lifetime
  "Uses a case named Duration"
  Duration(number)

rule counted (number : Int) : Lifetime
  "Uses a case named seconds"
  seconds(number)

rule keyed (number : Int) : Lifetime
  "Uses a case named keys"
  keys(number)

rule placed (number : Int) : Lifetime
  "Uses a case named put"
  put(number)

rule occurred (number : Int) : Lifetime
  "Uses a case named happened"
  happened(number)

rule present (number : Int) : Lifetime
  "Uses a case named Some"
  Some(number)

rule wrapped (number : Int) : Option Lifetime
  "Wraps a case in an Option"
  Some(Duration(number))

rule later (now : Int) : Int
  "Keeps the provided duration where no case applies"
  now + Duration(600) + seconds(Duration(1))

rule sameLifetime (first : Lifetime) (second : Lifetime) : Bool
  "Compares two lifetimes"
  first = second

invariant occurredAtClock [builtin/names]
  sameLifetime(happened(clock), happened(clock))

basis builtin/names
  "A loan has a due date"
  applies library/loan/due
