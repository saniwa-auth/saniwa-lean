# Vocabulary declarations

This page explains how a model declares its types, fixed values, and state.

## Overview

The rules, transitions, actions, invariants, and claims of a model use the names that the model declares. You can write the declarations in any order. [Claims](#claims) describes the one exception.

A model can also use types and values that are written in Lean. Declared names and handwritten names share the `Saniwa.Model` namespace. You therefore cannot declare a name that already exists.

## Example

The following declarations describe copies that readers borrow.

```text
identifier CopyId

identifier ReaderId

union CopyState
  Available
  Borrowed(ReaderId)

const staff : ReaderId [catalogue/default]
  "staff"

state
  copies : Map CopyId CopyState = {}
  readers : Set ReaderId = {}
```

`[catalogue/default]` names a [basis](#bases), which records why the model declares the constant.

## Types

There are six kinds of type declaration.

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

- `identifier` is an opaque string.
- `text` is a string that can have conditions.
- `enum` is a list of cases without values.
- `union` is a list of cases. Each case carries at most one value.
- `record` is a list of named fields.
- `duration` is a length of time. Its name must be `Duration`.

A type cannot refer to itself, either directly or through other types. A type cannot contain an event.

Wherever you write a type, you can use `Int`, `Bool`, a type name, `Option T`, `Set T`, and `Map K V`. Use parentheses to group them.

A case can have the same name as a built-in word, such as `Some`, `keys`, or `Duration`. Where a position needs that `enum` or `union`, the name means the case.

### Conditions of text types

A `text` type can have the conditions `charset`, `length`, and `uri`. Each condition appears at most once.

- `charset` is `ascii`, `base64url`, `unreserved`, `text`, or `multilineText`. [The intermediate representation](ir.md) defines these character sets.
- `length a..b` counts Unicode scalar values. Both bounds are inclusive.
- `uri` requires the value to be a URI.

Every text type `T` has a function `T.wellFormed`. The function checks whether a value from outside meets the conditions.

Lean does not define the URI syntax. For a `uri` type, `wellFormed` therefore calls an opaque function, and a proof cannot evaluate it. An empty value is never a URI.

## Constants and choices

```text
const firstShelf : ShelfCode [catalogue/default]
  "A-1"

const holdLifetime : Duration [hold/lifetime]
  Duration(600)

const quotas : Map ReaderId Int [catalogue/default]
  {"ann" => 2, "bob" => 3}

choices shelfChoices : Set (Option ShelfCode)
  {None, Some("B-2")}
```

A `const` is a value that the model fixes. `choices` lists candidate values for verification.

The value of a constant or of choices is a closed expression. It cannot read a local variable or the state. It can use other constants and choices, and it can call a rule whose parameters have no conditions.

You can pass a constant to a rule that has a condition on a parameter. The call is accepted when the value of the constant meets the condition.

Values can use these forms:

- a whole number such as `600`
- a duration such as `Duration(600)`
- a set such as `{a, b}`
- a map such as `{k => v}`
- the empty set or map `{}`

## State

```text
state
  clock : Int = 0
  copies : Map CopyId CopyState = {}
  readers : Set ReaderId = {"ann"}
  latest : Option CopyId = None
```

The state block defines the type `World` and the initial state `World.initial`. Every state variable needs an initial value, which is a value as described above.

A model has either one state block or a handwritten `World`.

## String literals

A string such as `"staff"` is a value of an `identifier` type or a `text` type. The position of the string decides its type. In `reader = "staff"` and in `"staff" = reader`, the type of `reader` decides it. `"a" = "b"` is not valid, because neither side has a known type.

A string of a `text` type must meet the `charset` and `length` conditions. An empty string means "no value", so the conditions do not apply to it. The URI syntax of a string is not checked.

## Missing map keys

`m[k]` returns a value even when the map `m` does not contain the key `k`. The returned value depends only on the type of the map values.

| Type | Value |
|---|---|
| `enum`, `union` | the first case |
| `Int`, `Duration` | zero |
| `Bool` | `false` |
| `identifier`, `text` | empty string |
| `Option` | `None` |
| `Set`, `Map` | empty |

Three types need more explanation.

- The first case of a `union` can carry a value. The missing value of the union then carries the missing value of that type.
- Each field of a `record` has the missing value of its type.
- A handwritten type uses its `Inhabited` instance.

`let x = m[k]` behaves differently. The operation does not happen when the map does not contain the key.

## Claims

A name that a claim passes to a rule or a transition can be a variable of the claim. For example, `copy` is a variable in `isAvailable(copy)` unless the model declares a constant or a state variable called `copy`.

`load_model` reads the whole file first, so the order does not matter. A Lean file that contains declarations is read from top to bottom. This also applies when you open a model file in an editor. Declare a constant or a state variable before any claim that passes it to a rule or a transition. Otherwise Saniwa reports an error at the later declaration.

## Bases

The following declarations need a basis:

- `const`
- `duration`
- a `text` type with at least one condition

A basis is optional for `identifier`, `enum`, `union`, `record`, `choices`, and a `text` type without conditions.

## Reserved names

- `World`, `Int`, `Bool`, and `Option` cannot be type names.
- `initial` cannot be the name of a state variable.
- A case or a field cannot use a name that Lean generates, such as `mk` or `ofNat`.
- To use a Lean keyword as the name of a case or a state variable, write it as `«open»`.

## Intermediate representation

The command `#saniwa_model` writes the [intermediate representation](ir.md), including declared types, constants, choices, state, and sources. [Writing a model](ir.md#writing-a-model) describes the command and the cases that it refuses. A model for this command declares all of its vocabulary. It cannot use types or values that are written in Lean.

The older command `#saniwa_ir` writes a different form. Its output does not yet include declared types, constants, choices, or state. The command lists the declarations that it leaves out.

The command `#saniwa_ir` fails when a rule, an action, or an invariant uses a constant, a set of choices, a string, or a map written as `{...}`. The output cannot express these values yet.
