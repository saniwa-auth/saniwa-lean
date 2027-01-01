import Tests.Support

register_requirement_ids library/loan/standing

structure Saniwa.Model.Incomparable where
  value : String
  deriving Inhabited

/--
error: external function unnamed needs at least one parameter. Use const for a fixed value
---
error: external function unmarked needs a basis. Write [ID] after the result type
---
error: missing summary string. Write it in double quotes on the line after the header
---
error: a parameter of an external function cannot have a condition
---
error: an external function cannot take or return an event: Entered
---
error: an external function cannot take or return an event: Entered
---
error: World is the state, so it cannot be used as a type here
---
error: the failure type of an external function must be a named type, not Int
---
error: World is the state, so it cannot be used as a type here
---
error: Incomparable has no Inhabited and DecidableEq instances, so it cannot be used here
---
error: duplicate parameter name: card
---
error: undefined type: Barcode
---
error: this declaration is not checked, because the definition of conditioned has an error
-/
#guard_msgs in
isolated load_model "Models/Externals/Errors/Signature.lean"

/--
error: a value is fixed, so it cannot use an external function: stampOf
---
error: a value is fixed, so it cannot use an external function: usualStamp uses stampOf
---
error: a value is fixed, so it cannot use an external function: stampOf
---
error: a value is fixed, so it cannot use an external function: stampOf
-/
#guard_msgs in
isolated load_model "Models/Externals/Errors/Values.lean"

/--
error: duplicate name: twice
---
error: duplicate name: twice
---
error: duplicate name: checked
---
error: duplicate name: limit
---
error: duplicate name: CardNumber
---
error: keys cannot be used, because it is the name of a provided definition
---
error: duplicate name: cards
-/
#guard_msgs in
isolated load_model "Models/Externals/Errors/Names.lean"

/--
error: the name duplicates a state variable: cards
-/
#guard_msgs in
isolated load_model "Models/Externals/Errors/StateFirst.lean"

/--
error: stampOf takes 1 arguments, but 2 are given
---
error: type mismatch: this position needs CardNumber, but the expression is Stamp
---
error: type mismatch: this position needs Bool, but the expression is Stamp
---
error: bad indentation: indent this line by 2 spaces (it has 4)
---
error: undefined name: stampOf
-/
#guard_msgs in
isolated load_model "Models/Externals/Errors/Calls.lean"
