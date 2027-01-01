# Limitations

English | [日本語](ja/limitations.md)

This page lists what saniwa-lean does not do yet. It covers the scope of the project, the language, the checks and the output.

## Scope

- There is no working OpenID Provider, and there is no code generation for one.
- The repository contains no rules from the OpenID Connect and OAuth standards, and no proofs about those protocols.
- The language is under development, and its syntax can change.

## Language

### Definitions written in ordinary Lean

You can declare types, state and external functions in the syntax of saniwa-lean. You can also write them by hand in ordinary Lean. Define handwritten ones in the `Saniwa.Model` namespace, and import them before the model. However, a model has either one `state` declaration or a handwritten `World`.

The following rules apply to handwritten definitions.

- Types: a `structure` or an `inductive`.
- State: the structure `Saniwa.Model.World`. Each field is a state variable.
- External functions: constants declared with `opaque`.

Because a handwritten external function is `opaque`, a proof cannot show that its result is a particular value. You therefore cannot build a counterexample that depends on the result.

The type of a state variable can be `Int`, `Bool`, `Option`, `Except`, `Saniwa.Model.Set`, `Saniwa.Model.Map`, or a type in `Saniwa.Model`. `Tests/Vocabulary.lean` has examples of these definitions.

### Reading a missing key

Except when `m[k]` is the whole value of a `let`, as in `let x = m[k]`, reading a key that the map does not have is not an error. `m[k]` gives the default value of the type. [Vocabulary declarations](vocabulary.md#missing-map-keys) lists the value for each type.

### Not supported

- A parameter of a `transition` cannot have a condition.
- A parameter of an external function cannot have a condition.
- The value of a `const`, of `choices` or of an initial state cannot use an external function.
- A rule with `where` conditions cannot be called in an `action`, an `invariant`, a `claim` or an `on` declaration.
- Declarations cannot be recursive.
- A model can have only one `history` declaration.
- `match` and `is` cannot handle a constructor that carries more than one value.
- Only a `transition` or an `action` can use `match` on the result of a rule with `records`. Such a `match` cannot use the `error` form, and lists every case of the failure type.
- A `match` cannot handle a result whose failure type has a case named `ok` or `error`. A `match` on the result of a rule with `records` rejects only `ok`.
- Keys of a map literal that are written differently but have the same value are not detected as duplicates. The later value is used.

## Checks

### Missing bases

When one line of `require` joins a condition that has a basis and a condition that has none, saniwa-lean does not detect the missing basis. See [Bases of rules](bases.md).

### Invariants and claims

Declaring an `invariant` does not prove it. A module has to run `#check_model`, as [Invariants](invariants.md) describes. saniwa-lean does not create proofs of claims.

The proofs of invariants have the following limits.

- A property that compares the states before and after a step cannot be declared as an invariant.
- The proofs need a `state` declaration. They do not support a handwritten `World`.
- `prove_obligations` does not prove every true obligation. You have to write the remaining proofs in Lean.
- `#saniwa_ir` does not require the proofs.

### URI syntax of strings

saniwa-lean does not check the URI syntax of a string literal.

The function `wellFormed` of a `text` type with the `uri` condition has a known problem. When you run it, it returns `false` for every value, including valid URIs. Proofs are not affected.

### Declarations that are reported as undefined

A correct model can fail with `undefined name` in the following two cases. To avoid the error, declare the constant earlier.

- A transition passes a constant to `also(...)`, and the constant is declared after the `state` block.
- A `union` has a case named `happened`. A declaration uses a constant in the value of that case, as in `happened(limit)`, and the constant is declared later.

### Claims and names from another file

Suppose that two `load_model` commands read two files. A claim in the first file has a variable, and the second file declares a constant or a state variable with the same name. saniwa-lean does not report this. The claim still treats the name as a variable and covers all of its values.

### Quotes from sources

saniwa-lean does not compare a quote with the original document. The value of `verified` is the author's statement of whether the quote was compared.

## Output

### Models that `#saniwa_model` rejects

The command writes nothing for a model with any of the following.

- A type, a constant, an external function or `World` that is written in Lean
- The type name `Duration` without a `duration` declaration
- A basis or a design decision that refers to an ID without a `requirement` or `design_decision` declaration
- A mark that refers to a basis that is not declared
- A non-empty string of a `text` type with the `uri` condition
- A map literal whose keys may be equal
- `m[k]` on a map of events, outside a `let`
- A length bound above `9007199254740991`
- A type and an event with the same name
- A syntax error above the command
- A declaration that has an error, including a claim or a source declaration
- A `load_model` command that fails
- A declaration that is still waiting for another one
- The same name declared in two modules

The check for syntax errors has two known problems with syntax that the file itself defines. [Intermediate representation](ir.md#writing-a-model) describes them.

### Models that `#saniwa_ir` rejects

The command fails for a model with any of the following.

- A rule with `where` conditions, or a rule that calls such a rule
- A rule with `records`
- A rule whose parameters, result or expressions include an event type
- An action that runs a transition that applies an event
- An action that uses `match` on the result of a rule with `records`, directly or in a transition that it runs
- An invariant that uses `happened`
- A rule, action or invariant that uses a map literal. This includes `{}` for an empty map, and a literal in a transition that the action runs.
- A rule, action or invariant that uses a `const` or `choices` declaration or a string literal. This includes a use in a transition that the action runs.
- An `actor`, `document`, `requirement` or `design_decision` declaration

### What the output of `#saniwa_ir` leaves out

- Claims
- `event`, `on`, `history` and `group` declarations
- Type definitions, both declared and handwritten
- `const` and `choices` declarations
- The `state` declaration and state variables with their initial values
- External function declarations
- Transitions that no action runs

When the command writes the file, it prints a list of omitted declarations. The list covers declared types and fixed values. It also covers declared external functions and the state.

### The intermediate representation

- [`#saniwa_model`](ir.md#writing-a-model) writes a model in the format that [Intermediate representation](ir.md) defines. A model cannot declare settings, deployment parameters or counterexamples yet.
- The format has version `0`. It can change without a new version number.
