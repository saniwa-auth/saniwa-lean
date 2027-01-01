# Vocabulary declarations

A model declares its own types, values, and state. Rules, transitions, actions, invariants, and claims of the same model use them. The order of declarations does not matter.

A model can also use a vocabulary that is written in Lean. Declared names and handwritten names share the `Saniwa.Model` namespace, so a name cannot be declared twice.

## Types

```text
identifier ReaderId

text ShelfCode [catalogue/shelf-code]
  charset unreserved
  length 3..8

enum Condition
  Good
  Worn

union CopyState
  Available
  Borrowed(ReaderId)

record Copy
  shelf : ShelfCode
  state : CopyState
  holders : Set (Option ReaderId)

duration Duration [catalogue/duration]
```

- `identifier` is an opaque string value.
- `text` is a string with conditions. The conditions are `charset`, `length`, and `uri`. Each condition appears at most once.
- `enum` is a list of cases without values.
- `union` is a list of cases. A case carries at most one value.
- `record` is a list of named fields.
- `duration` must be named `Duration`.

A type cannot refer to itself, directly or through other types. A type cannot contain an event.

A type position accepts `Int`, `Bool`, a type name, `Option T`, `Set T`, `Map K V`, and parentheses.

### Conditions of text types

The charsets are `ascii`, `base64url`, `unreserved`, `text`, and `multilineText`. `length a..b` counts Unicode scalar values, and both bounds are inclusive. [The intermediate representation](ir.md) defines each charset.

Each text type `T` has a function `T.wellFormed`. It returns whether a value from outside satisfies the conditions. Lean does not define the URI syntax, so `wellFormed` of a `uri` type calls an opaque function and proofs cannot evaluate it. An empty value is never a URI.

## Constants and choices

```text
const firstShelf : ShelfCode [catalogue/default]
  "A-1"

choices shelfChoices : Option ShelfCode
  Some("B-2")
```

A `const` is a value that the model fixes. `choices` are candidate values for verification.

A value is a closed expression. It cannot read a local variable or the state. It can refer to other constants and choices.

## State

```text
state
  copies : Map CopyId Copy = {}
  readers : Set ReaderId = {}
  latest : Option CopyId = None
```

A model has one state block, or a handwritten `World`, but not both. Every state variable needs an initial value. `{}` is the empty `Set` or `Map`. The block defines `World` and `World.initial`.

## String literals

`"..."` is a value of an `identifier` type or a `text` type. The literal takes its type from its position. For example, `reader = "staff"` is valid, but `"staff" = reader` is not, because the type of the left side is unknown.

A literal of a `text` type must satisfy `charset` and `length`. The empty string means "no value", so the conditions do not apply to it. The URI syntax of a literal is not checked.

## Values of missing keys

`m[k]` returns a value even when the map does not contain `k`. That value depends only on the value type.

| Type | Value |
|---|---|
| `enum`, `union` | the first case |
| `Int`, `Duration` | zero |
| `Bool` | `false` |
| `identifier`, `text` | the empty string |
| `Option` | `None` |
| `Set`, `Map` | empty |

- When the first case of a `union` carries a value, that value is the missing value of its type.
- A `record` takes the missing value of each field.
- A handwritten type uses its `Inhabited` instance.

A `let` binding of the form `let x = m[k]` is different. The operation does not happen when the key is absent.

## Bases

A basis is required for `const`, `duration`, and a `text` type with at least one condition. It is optional for `identifier`, `enum`, `union`, `record`, `choices`, and a `text` type without conditions.

## Reserved names

- `World`, `Int`, `Bool`, and `Option` cannot be type names.
- `initial` cannot be a state variable name.
- A case or a field cannot have the name of a definition that Lean generates, such as `mk` or `ofNat`.
- A case or a state variable that is named like a Lean keyword needs `«»`.

## Intermediate representation

`#saniwa_ir` does not yet include declared types, constants, choices, or state. It reports the names of the declarations that it leaves out.

It fails when a rule, an action, or an invariant uses a constant, a set of choices, or a string literal, because the output cannot express the value.
