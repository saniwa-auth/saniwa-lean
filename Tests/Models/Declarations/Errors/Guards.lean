import Saniwa.Syntax

enum Condition
  Good
  Worn

const worn : Condition [catalogue/default]
  Worn

rule steady (condition : Condition where condition = Good) : Bool
  "Needs a good copy"
  true

rule steadyWorn : Bool
  "Passes a constant that does not meet the condition"
  steady(worn)

basis catalogue/default
  "The catalogue starts with fixed values"
  decision catalogue/design/default
