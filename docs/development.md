# Development

English | [日本語](ja/development.md)

This page describes the repository layout. It also explains what the build, the tests and CI check.

## Repository layout

- `Saniwa/`: the implementation of the language
  - `Lex.lean`, `Grammar.lean`, `Grammar/`, `Layout.lean`: syntax and indentation rules
  - `Syntax.lean`, `Load.lean`: commands, and loading of model files
  - `Deps.lean`, `Env.lean`, `State.lean`: registration of declarations and the order of processing
  - `ToCore.lean`, `ToCore/`, `Core.lean`, `Core/`: checks on declarations and the internal representation
  - `Emit.lean`, `Emit/`, `Events.lean`, `Obligation.lean`: generation of Lean definitions and proofs of parameter conditions
  - `Prelude.lean`, `Outcome.lean`, `Lemmas.lean`: types that generated definitions use, and lemmas for proofs
  - `Preservation.lean`, `Preservation/`: the obligations of invariants, their proofs and `#check_model`
  - `Ir.lean`: the output of `#saniwa_ir`
  - `SourceCheck.lean`: detection of syntax errors above `#saniwa_model`
  - `Ir/`: types and JSON reader and writer of the `saniwa.ir` format, a checker for references, dates and string values, and the translation for `#saniwa_model`
- `Saniwa.lean`: the root module of the library
- `Tests.lean`, `Tests/`: tests. `Tests/Models/` holds the models that the tests load.
- `docs/`: documents. The Japanese versions are in `docs/ja/`.
- `.github/workflows/ci.yml`: the CI definition

## Lean version

`lean-toolchain` pins Lean 4.37.1. When you change the version, also update the following.

- `LEAN_VERSION` and `LEAN_SHA256` in `.github/workflows/ci.yml`
- The version check in `Tests.lean`

## Build and test

### `lake build`

This command builds the default target, `Saniwa`: `Saniwa.lean` and the modules that it imports. It does not run the tests. A warning is treated as an error.

### `lake test`

This command builds the `Tests` library. The checks run during the build. The main checks are as follows.

- The generated Lean definitions agree with an interpretation of the `#saniwa_ir` JSON, for test models and prepared inputs.
- The generated Lean definitions also agree with an interpretation of the `#saniwa_model` JSON. The interpreter follows `docs/ir.md` and does not use the implementation of the language.
- Wrong models produce the expected error messages.
- An event value cannot be built outside its maker.
- Documents in the `saniwa.ir` format can be read and written, and the checker for references, dates and string values reports the expected problems.
- Theorems use no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check covers only the `Saniwa` and `Tests` modules that `Tests/Axioms.lean` imports, directly or indirectly.
- The Lean version is the expected one.

A change to a file in `Tests/Models/` causes `Tests` to be built again.

## CI

CI runs on pull requests and on pushes to `main`, on Ubuntu 24.04.

1. Download the official Lean distribution from the GitHub releases.
2. Verify the SHA-256 checksum of the downloaded file.
3. Check that `lean-toolchain` matches `LEAN_VERSION`.
4. Run `lake build`.
5. Run `lake test`.
