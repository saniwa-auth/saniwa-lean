# saniwa-lean
OpenID Connect specification DSL built on Lean 4

## Build and test
This project uses Lean 4.37.1. The `lean-toolchain` file pins the Lean version.

You can build the project with `lake build`. You can test the project with `lake test`.

CI downloads the official Lean distribution. CI verifies the SHA-256 checksum of the distribution. CI then runs `lake build` and `lake test`.

## Documentation
[Vocabulary declarations](docs/vocabulary.md) explains how a model declares its types, values, and state.
