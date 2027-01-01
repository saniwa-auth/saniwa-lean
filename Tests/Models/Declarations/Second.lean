import Saniwa.Syntax

identifier Barcode

union Wrapping
  Bare
  Wrapped(Barcode)

record Jacket
  code : Barcode
  wrapping : Wrapping
