import Tests.Support
import Tests.Declarations.Ids

/--
error: a text type with conditions such as Unbased needs a basis. Write [ID] after the name
---
error: unknown charset digits. The charsets are ascii, base64url, unreserved, text, multilineText
---
error: "uri" appears twice
---
error: the minimum length 3 exceeds the maximum length 2
---
error: enum NoCases has no case. Write each case on an indented line
---
error: duplicate case: Again
---
error: an enum case carries no value: Held. Use union for cases with values
---
error: ofNat cannot be used as a case name, because Lean generates a definition with this name
---
error: open is a reserved word. Write «open» to use it as a name
---
error: case Pair takes at most one value. Use a record to group values
---
error: write a type inside the parentheses of Nothing, or remove them
---
error: record NoFields has no field. Write each field on an indented line
---
error: mk cannot be used as a field name, because Lean generates a definition with this name
---
error: duplicate field: one
---
error: a declared type, value, or state variable cannot contain an event: Noted
---
error: World cannot be used as a type name, because saniwa provides it
---
error: Bool cannot be used as a type name, because saniwa provides it
---
error: Set cannot be used, because it is the name of a provided definition
---
error: duplicate name: ReaderId
---
error: duplicate name: note
---
error: a duration type must be named Duration
---
error: the duration type Duration needs a basis. Write [ID] after the name
---
error: ReaderId is not a record type
---
error: undefined type: Vanished
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Types.lean"

/--
error: const unbased needs a basis. Write [ID] after the type
---
error: a value cannot read the state variable readers
---
error: stable has conditions on its parameters, so it cannot be called inside a value
---
error: undefined name: Good
---
error: "a b c" has a character outside the charset unreserved of Shelf
---
error: "ab" has 2 characters, but Shelf needs 3..8
---
error: a string is a value of a declared identifier or text type, but this position needs Bool
---
error: cannot determine the type of this string. Use a string where an identifier or text type is expected
---
error: cannot determine the type of this string. Use a string where an identifier or text type is expected
---
error: this declaration is not checked, because the definition of short has an error
---
error: this declaration is recursive. Recursive definitions are not allowed
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Values.lean"

/--
error: state variable readers needs an initial value. Write = <value> after the type
---
error: this declaration is not checked, because the definition of the state block has an error
---
error: this declaration is not checked, because the definition of the state block has an error
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateLines.lean"

/--
error: initial cannot be used as a state variable name, because World.initial is the initial state
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateReserved.lean"

/--
error: type mismatch: this position needs Int, but the expression is a Set
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateEmptyInt.lean"

/--
error: None cannot be used, because it is the name of a provided definition
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateProvided.lean"

/--
error: a state block needs at least one variable. Write each variable on an indented line
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateEmpty.lean"

/--
error: only one state block is allowed
---
error: the name duplicates a state variable: ready
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateTwice.lean"

/--
error: bad indentation: start a new line here and indent it by 2 spaces
---
error: bad indentation: indent this line by 2 spaces (it has 4)
---
error: bad indentation: indent this line by 2 spaces (it has 1)
---
error: bad indentation: start a new line here and indent it by 2 spaces
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Layout.lean"

/--
error: expected ')'
---
error: undefined type: Set
---
error: this declaration is not checked, because the definition of Seat has an error
---
error: this declaration is not checked, because the definition of the state block has an error
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Syntax.lean"

/--
error: open is a reserved word. Write «open» to use it as a name
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/StateKeyword.lean"

/--
error: this declaration is not checked, because the definition of the state block has an error
---
error: this declaration is not checked, because the definition of the state block has an error
---
error: this declaration is not checked, because the definition of touch has an error
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is not checked, because the definition of Tree has an error
---
error: this declaration is not checked, because the definition of Tree has an error
---
error: this declaration is recursive. Recursive definitions are not allowed
---
error: this declaration is not checked, because the definition of loops has an error
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Recursive.lean"

/--
error: steady requires condition = Good for parameter condition, but this is not established at this position.
This call must establish worn = Good.
Conditions known at this position:
  (none)
To fix: write "require worn = Good else <failure value>" before the call, or call steady inside a match or if branch where worn = Good holds.
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Guards.lean"

/--
error: duplicate key in a Map: "ann"
---
error: "a b c" has a character outside the charset unreserved of ShelfCode
---
error: "ab" has 2 characters, but ShelfCode needs 3..8
---
error: a string is a value of a declared identifier or text type, but this position needs Int
---
error: cannot determine the type of this string. Use a string where an identifier or text type is expected
-/
#guard_msgs in
isolated load_model "../Models/Declarations/Errors/Literals.lean"
