# saniwa-lean

English | [日本語](README.ja.md)

The purpose of this project is to make it possible to build an OpenID Provider that combines conformance to the standards with freedom of implementation.

saniwa-lean works toward that goal with a specification language built on [Lean 4](https://lean-lang.org/). You describe the behavior of a system as a model and record the requirements behind it. saniwa-lean turns the model into Lean definitions, so that you can prove properties of the model in Lean.

## Status

The language is under development and its syntax can change. The repository does not contain any OpenID Connect or OAuth rules yet. Its only models are small test examples, such as a library that lends books.

Available now:

- Declaring types, constants, external functions, state, rules, state transitions, actions, events, invariants and claims
- Declaring source documents, requirements and design decisions, and linking rules to them
- Generating Lean definitions from a model
- Checking which claims have a proof
- Proving that invariants hold in every state that a model can reach
- Writing a model as JSON in the [intermediate representation](docs/ir.md) with `#saniwa_model`

Not available:

- **A working OpenID Provider, or code generation for one**
- Rules from the OpenID Connect and OAuth standards, and proofs about those protocols

See [Limitations](docs/limitations.md) for the full list.

## How it works

```mermaid
flowchart LR
  model["Model<br>rules, actions, claims"]
  defs["Lean definitions"]
  proofs["Proofs written in Lean"]
  check["#check_claims<br>reports unproved claims"]
  model -->|generates| defs
  defs --> proofs --> check
```

## Build and test

Install the Lean version in `lean-toolchain`, and then run:

```sh
lake build
lake test
```

## Documentation

- [Specification language](docs/language.md): declarations, and the checks on a model
- [Vocabulary declarations](docs/vocabulary.md): types, fixed values, external functions and state
- [Invariants](docs/invariants.md): proving invariants, and what the proofs cover
- [Bases of rules](docs/bases.md): where to write a basis, and what `require` accepts
- [Intermediate representation](docs/ir.md): the JSON format for models, still unfinished
- [Limitations](docs/limitations.md): what the language and the checks do not cover
- [Development](docs/development.md): the repository layout, tests and CI

## License

saniwa-lean is released under the [MIT License](LICENSE).
