# Invariants

English | [日本語](ja/invariants.md)

This page explains how to prove that the invariants of a model hold in every state that the model can reach.

## Overview

Declaring an `invariant` does not prove it. A Lean module that imports `Saniwa.Preservation` generates the propositions to prove, proves them and checks the result.

saniwa-lean proves the following for each invariant.

- The invariant holds in the initial state.
- When all invariants hold and an action happens, the invariant holds afterwards.

From these two facts, the invariant holds in every reachable state.

## Usage

```lean
import Saniwa.Preservation

load_model "Library.lean"

#model_obligations

prove_obligations

#check_model
```

Write these commands after the last declaration of the model.

### `#model_obligations`

This command generates the following declarations.

- `Obligation.<invariant>.initial`: the invariant holds in the initial state.
- `Obligation.<invariant>.<action>`: the action preserves the invariant.
- `Reachable`: the states that actions can reach from the initial state.

### `prove_obligations`

This command tries one general tactic on each obligation. A successful proof becomes the theorem `Obligation.<invariant>.<action>.proof`, or `Obligation.<invariant>.initial.proof`. The command lists the obligations that it did not prove. The list is not an error.

### `#check_model`

This command does the following.

- It checks the claims, as [`#check_claims`](language.md#checking-the-proofs-of-claims) does.
- It computes the obligations from the model again, and searches for a theorem with exactly that statement for each of them.
- It accepts only proofs that use no axioms other than `propext`, `Quot.sound` and `Classical.choice`. A proof that uses `sorry` is an error.
- When every obligation has a proof, it generates the theorem `Invariant.<invariant>` and checks it with the Lean kernel.

```lean
Invariant.borrowersAreMembers : ∀ s, Reachable s → Subject.borrowersAreMembers s = true
```

Nothing requires the proofs unless a module runs `#check_model`. [`#saniwa_ir`](ir.md) does not require them.

## Steps and states

- A step is an action that happens. The action returns `some`. An `attacker action` is also a step.
- A transition that no action runs is not a step.
- A `pick` or a `generate` covers every element of its set.
- In a model that applies events or reads them, a state is a `World` together with a `History`.
- Every statement covers every implementation of the [external functions](vocabulary.md#external-functions). `Reachable` uses the same implementation in all steps.

## Auxiliary invariants

An obligation of an action assumes only that all invariants hold before the step. It does not assume that the state is reachable. An invariant can therefore hold in every reachable state and still have no proof. Declare another invariant that describes what the step relies on.

```text
transition giveBack (book : BookId)
  match shelf[book]
    Borrowed member => shelf[book] := Shelved
      lastReader[book] := member
    Shelved => disabled

invariant lastReadersAreMembers [library/records]
  for all book in keys(lastReader) : lastReader[book] in members

invariant borrowersAreMembers [library/records]
  for all book in keys(shelf) : not (shelf[book] is Borrowed(member) where member not in members)
```

Without `borrowersAreMembers`, the return of a book cannot preserve `lastReadersAreMembers`. A state in which a stranger holds a book satisfies that invariant, and the return records the stranger. Write an auxiliary invariant as an ordinary `invariant`. `Tests/Models/Preservation/Auxiliary.lean` has the whole model.

## Writing the remaining proofs

Write a theorem whose type is the obligation. Place it before `#check_model`.

```lean
theorem addKeepsGenresCovered : Obligation.everyGenreHasABook.add := by
  intro book genre s s' _ covered _ step
  ...
```

The variables of an obligation of an action are in this order.

1. The implementations of the external functions. `intro` takes them as `_`.
2. The values that the action picks.
3. The state before the step, and the history before the step when the model has one.
4. The state after the step, and the history after the step when the action changes it.
5. One hypothesis for each invariant, in the order of the invariant names.
6. The step.

`Tests/Preservation/Catalogue.lean` has a complete proof.

An obligation can also be false. To show this, prove its negation with a concrete state.

```lean
open Saniwa.Model

theorem uncheckedTerminalBreaks : ¬ Obligation.borrowersAreMembers.borrowUnchecked := by
  intro kept
  have broken := kept ⟨"atlas"⟩ ⟨"eve"⟩ World.initial _ (by decide) rfl
  exact absurd broken (by decide)
```

The state in such a proof does not have to be reachable. To show that a reachable state breaks the invariant, build it with the constructors of `Reachable`, as `Tests/Preservation/Terminal.lean` does.

## Vacuous proofs

An action that never happens preserves every invariant. Suppose that a mistake in a condition makes an action impossible. The obligations of that action are then proved, and the result looks the same as a real proof. Run the important actions on concrete states, for example with `#guard`, to confirm that they can happen.

## Requirements on the model

- The model needs a `state` declaration. A handwritten `World` has no initial state.
- The model needs at least one invariant and at least one action.
- An action cannot be named `initial`, or have the name of a definition that Lean generates for `Reachable`, such as `rec`.

When you add a declaration after `#model_obligations`, `#check_model` reports an error.
