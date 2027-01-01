import Saniwa.Syntax

enum Condition Good
    Worn

record Label
 condition : Condition

const usual : Condition [catalogue/default] Good

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
