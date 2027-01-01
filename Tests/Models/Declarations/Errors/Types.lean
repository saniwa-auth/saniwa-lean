import Saniwa.Syntax

event Noted { reader : ReaderId } from note

rule note (reader : ReaderId) : Noted
  "Notes a reader"
  Noted { reader : reader }

identifier ReaderId

text Unbased
  length 1..2

text BadCharset [catalogue/default]
  charset digits

text Twice [catalogue/default]
  uri
  uri

text Reversed [catalogue/default]
  length 3..2

enum NoCases

enum Repeated
  Again
  Again

enum WithValue
  Held(ReaderId)

enum Generated
  ofNat

enum Keyword
  open

union TwoValues
  Pair(ReaderId, ReaderId)

union EmptyParens
  Nothing()

union Endless
  More(Endless)

record First
  next : Option Second

record Second
  back : Set First

record NoFields

record Constructor
  mk : Int

record SameField
  one : Int
  one : Int

record HoldsEvent
  seen : Set Noted

record Unknown
  gone : Vanished

enum World
  Here

enum Bool
  Yes

enum Set
  One

identifier ReaderId

enum note
  Musical

duration Span [catalogue/default]

duration Duration

record Code
  value : Int

rule makeRecord (reader : ReaderId) : Bool
  "Builds an identifier with record syntax"
  reader = ReaderId { }

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
