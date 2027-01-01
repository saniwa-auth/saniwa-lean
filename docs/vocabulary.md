# Vocabulary declarations

English | [日本語](ja/vocabulary.md)

This page explains how a model declares its types, fixed values, external functions and state.

## Overview

The rules, transitions, actions, invariants, and claims of a model use the names that the model declares. You can write these declarations in any order. [Claims](#claims) describes the one exception. Source declarations have their own rule, which [Specification language](language.md#order-of-declarations) describes.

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

## External functions

An external function is a function that the model uses but does not define. A digest function and a parser are examples. The model declares the signature, and the proofs cover every implementation.

An external function does not read the state or a setting. The same arguments always give the same result.

### Declaration

```text
external sha256 (input : CodeVerifier) : CodeChallenge [digest/sha256]
  "Computes the SHA-256 digest"

external parseClient (id : ClientId) : ClientParts or ParseError [client/contract]
  "Splits a client identifier into its parts"

rule verifies (verifier : CodeVerifier) (challenge : CodeChallenge) : Bool
  "Reports whether the verifier matches the challenge"
  sha256(verifier) = challenge

rule hostedAt (id : ClientId) (host : HostName) : Bool
  "Reports whether the client is hosted at the host"
  match parseClient(id)
    ok(parts) => parts.host = host
    Malformed => false
```

- A declaration needs at least one parameter, a [basis](#bases), and a summary.
- The result is a type, or `T or E` where `E` is a named type.
- A parameter cannot have a condition.
- A signature cannot contain an event or `World`.
- The value of a constant, of choices, and of an initial state cannot use an external function, because these values are fixed.

### Generated definitions

Each external function becomes a type class with one field, `run`.

```lean
class Saniwa.Model.sha256.External where
  run : CodeVerifier → CodeChallenge
```

A definition that uses the function, directly or through another definition, takes the class as an instance argument. Other definitions do not change. The arguments are in the order of the function names.

```lean
Subject.verifies [Saniwa.Model.sha256.External] :
  CodeVerifier → CodeChallenge → Bool
```

saniwa-lean declares no instance.

### Claims about external functions

A claim holds for every implementation of the functions that it uses.

```text
claim "A matching challenge is the digest of the verifier"
  premise verifies(verifier, challenge)
  conclusion sha256(verifier) = challenge
  proof external
```

The proposition starts with `∀ [Saniwa.Model.sha256.External]`. A proof introduces the instance with `intro _`.

```lean
theorem matchingIsDigest :
    Claim.«A matching challenge is the digest of the verifier» := by
  intro _ verifier challenge matching
  simpa [Subject.verifies] using matching
```

### Tests and counterexamples

A test gives an instance to run the definitions. Give the instance a name, so that two modules do not generate the same name.

```lean
instance testDigest : Saniwa.Model.sha256.External :=
  ⟨fun verifier => ⟨"digest of " ++ verifier.value⟩⟩

#guard Subject.verifies ⟨"abc"⟩ ⟨"digest of abc"⟩
```

To show that a property does not hold for every implementation, choose the implementation in the theorem.

```lean
theorem someDigestRejects :
    ∃ (impl : Saniwa.Model.sha256.External) (verifier : Saniwa.Model.CodeVerifier),
      @Subject.verifies impl verifier ⟨"fixed"⟩ = false :=
  ⟨⟨fun _ => ⟨"other"⟩⟩, ⟨"abc"⟩, by decide⟩
```

You can break an invariant in the same way. Give a state that satisfies the invariant, run a transition with your instance, and check that the new state does not satisfy it.

### Events and history

An event carries a proof that its rule returned it. If that rule uses external functions, the proof is about one implementation of them. The event type therefore takes the same instance arguments.

- An event that one implementation created is not a value of the type for another implementation.
- `Subject.History` takes the arguments of all the events that it lists.
- `World` never takes an argument, because the state cannot contain an event.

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

A name can be a variable of a claim when the claim passes it to a rule, a transition or an external function, or uses it as a key of a state map. For example, `copy` is a variable in `isAvailable(copy)` unless the model declares a constant or a state variable called `copy`.

`load_model` reads the whole file first, so the order does not matter. A Lean file that contains declarations is read from top to bottom. This also applies when you open a model file in an editor. Declare a constant or a state variable before any claim that uses it in one of these places. Otherwise saniwa-lean reports an error at the later declaration.

## Bases

The following declarations need a basis:

- `const`
- `duration`
- `external`
- a `text` type with at least one condition

A basis is optional for `identifier`, `enum`, `union`, `record`, `choices`, and a `text` type without conditions.

## Reserved names

- `World`, `Int`, `Bool`, and `Option` cannot be type names.
- `initial` cannot be the name of a state variable.
- A case or a field cannot use a name that Lean generates, such as `mk` or `ofNat`.
- To use a Lean keyword as the name of a case or a state variable, write it as `«open»`.

## Intermediate representation

The command `#saniwa_model` writes the [intermediate representation](ir.md), including declared types, constants, choices, external functions, state, and sources. [Writing a model](ir.md#writing-a-model) describes the command and the cases that it refuses. A model for this command declares all of its vocabulary. It cannot use types or values that are written in Lean.

The older command `#saniwa_ir` writes a different form. Its output does not yet include declared types, constants, choices, external functions or state. The command prints a list of the declarations of these kinds that it leaves out. A call of an external function appears as a call.

The command `#saniwa_ir` fails when a rule, an action, or an invariant uses a constant, a set of choices, a string, or a map written as `{...}`. The output cannot express these values yet.
