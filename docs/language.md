# Specification language

English | [日本語](ja/language.md)

This page describes what you can declare in a saniwa-lean model and how the language checks it. It also shows what Lean receives from a model.

## Parts of a model

A model builds on definitions written in ordinary Lean.

- Types, state and external functions: you define them in ordinary Lean. [Limitations](limitations.md) explains how.
- Declarations: you write them in the syntax of saniwa-lean.
- Proofs: you write them as Lean theorems.

## Declarations

### Behavior

- `rule`: a function that does not read the state. Its body is an expression, a `match`, or a list of `require` steps followed by `ok`. With `or` in the result type, a rule can return a failure. With `records`, a failing rule can also record an event. A parameter can have a condition after `where`.
- `transition`: a named change of the state. It reads and updates state variables. A transition can run another transition with `run`. The caller can add updates with `also` at the place where the callee writes `also(...)`. A transition does not happen in the following cases.
  - A `require` condition is false.
  - It reaches `disabled`.
  - The map in `let x = m[k]` does not have the key.
  - A transition that it runs with `run` does not happen.
- `action`: one step of the system. `pick` and `generate` choose an input from a set, and `generate` is for a value that the system creates. `no response` records why the action sends no response. An action does not happen in the same cases as a transition. It also does not happen when the value of a `pick` or `generate` is not in the set.
- `attacker action`: a step that an attacker can take.
- `event`: the type of a record of something that happened. `from` names the only rule that can create the event.
- `on`: how the state changes when an event is applied with `apply`.
- `history`: the event types whose applied events the history keeps.
- `group`: one name for several state variables. You can use the name in `unchanged`.

The test model of a library, `Tests/Models/Library.lean`, declares an event and the rule that creates it as follows.

```lean
event BookLent { book : BookId, member : MemberId, loan : LoanId, at : Int } from lend
```

```lean
rule lend (book : Book where book.state = OnShelf) (bookId : BookId) (loanId : LoanId) (now : Int)
    (checked : StandingChecked where checked.at = now)
    : BookLent or LendError records LendRefused
  "Lends a book to a member whose standing has been confirmed"
  require withinLimit(checked.member)
    else LimitReached   [loan/limit]
  require not reservedByOther(book, checked.member)
    else Reserved record LendRefused { book : bookId, member : checked.member }
  ok BookLent { book : bookId, member : checked.member, loan : loanId, at : now }
```

### Properties

- `invariant`: a condition on the state and the history. It must have the ID of a basis.
- `claim`: a statement that the premise implies the conclusion. An otherwise undefined name becomes a variable when it is an argument of a call or a key of a state map. The claim covers every value of its variables. A claim that reads the state also covers every state. Each claim says `proof pending` or `proof external`.

```lean
claim "A book that is not on the shelf is not available"
  premise not isOnShelf(book)
  conclusion available(book) is error
  proof external
```

### Sources and bases

- `actor`: a party that a requirement applies to.
- `document`: a source document, with its version, date, status and URL.
- `requirement`: a requirement in a document, with its section, level, subject, condition and quote.
- `design_decision`: a decision of the model author, with its reason.
- `basis`: the requirements and design decisions that justify a part of the model. `applies`, `partial` and `stricter` state how the model follows a requirement. `partial` and `stricter` need a reason after `because`. `decision` names a design decision.

An ID in brackets, such as `[loan/limit]`, links a rule, a part of a rule, or an invariant to a basis.

```lean
basis loan/limit
  "A member has a limit on loans"
  stricter library/loan/limit
           because "The limit also applies to staff."
```

## Loading a model

You can load a model from a file, or write the declarations directly in a Lean file.

### With `load_model`

The `load_model` command reads a model file. The path is relative to the file that contains the command. `Tests/Load.lean` loads the library model as follows.

```lean
load_model "Models/Library.lean"
```

A model file has the following rules.

- Its first import is `import Saniwa.Syntax`.
- Every other import names a module that is already loaded.
- It contains only declarations. It cannot contain ordinary Lean code.

### Directly in a Lean file

A file that imports `Saniwa.Syntax` can contain declarations. The same file can also contain ordinary Lean code.

### Order of declarations

A declaration can call a rule that is declared later. `load_model` processes source declarations first, so their order in the file does not matter. When you write directly in a Lean file, put a source declaration before the declarations that refer to it.

## Checks on a model

### Conditions on parameters

At each call of a rule with `where` conditions, saniwa-lean proves the conditions automatically. It tries `assumption`, `simp_all` and `grind` in this order. The proof can use an earlier `require` and the conditions of the surrounding `if` and `match`. The option `saniwa.obligation` selects the tactic. A call whose conditions are not proved is an error.

The rule `lend` requires `book.state = OnShelf`. The transition that calls it checks the condition first.

```lean
      require book.state = OnShelf
      match lend(book, bookId, loanId, clock, checked)
```

### Who can create an event

Only the rule named by `from` can write a value of an event. The generated Lean type has a private constructor and holds a proof that this rule returned the value.

### Bases

Each of the following is an error.

- An ID in brackets has no `basis`.
- A `basis` is declared, but no ID in brackets refers to it.
- A `require` step of a rule has no ID, and its condition calls no rule that has a basis.
- A `basis` names an unknown requirement or design decision ID.

You declare the IDs with `requirement` and `design_decision`. To use an ID without such a declaration, register it in Lean with `register_requirement_ids` or `register_decision_ids` before the model is loaded.

### Sources

- The date of a document is an existing day in the form `YYYY-MM-DD`.
- The ID of a requirement starts with the ID of a declared document.
- A requirement of a document with `keywords none` has the level `none`.
- The parent named by `under` is a declared requirement of the same document. The chain of parents has no cycle.
- The subject of a requirement is a declared `actor` or `unspecified`.
- `relates` lists known requirement IDs without duplicates.
- An empty text and a duplicate ID are errors.

### Other checks

A wrong name or type is an error. A `match` must cover every case. One path cannot update the same state variable twice. An `on` declaration must update every state variable or list it in `unchanged`.

## Generated Lean definitions

The names of declarations become names in the `Subject` namespace. For example, `rule lend` becomes `Subject.lend`.

- `rule`: a function. A `where` condition becomes a proof parameter.
- `event`: a record type. saniwa-lean also generates a type that holds only the fields, such as `Subject.BookLent.Data`.
- `transition` and `action`: a function that takes the state, `Saniwa.Model.World`, and returns the next state as an `Option`. The result is `none` when the operation does not happen. An operation that applies events also takes and returns the history, `Subject.History`.
- `invariant`: a function that returns a `Bool`.
- `claim`: a proposition in the `Claim` namespace.
- `history`: the structure `Subject.History`.
- `on`: a function that updates the state, such as `Subject.BookLent.apply`.
- `group`, `basis` and source declarations: no definition.

`Saniwa/Lemmas.lean` has lemmas about the sets, maps and durations in the generated definitions. Use them with `import Saniwa.Lemmas`.

## Checking the proofs of claims

The `#check_claims` command searches the current file and the imported modules for theorems whose type is the proposition of a claim. A proof of the claim above is a theorem of type `Claim.«A book that is not on the shelf is not available»`.

The results are as follows.

- `proved`: a proof uses no axioms other than `propext`, `Quot.sound` and `Classical.choice`.
- `not proved`: a `proof pending` claim has no proof. This is an information message.
- A `proof external` claim without a proof is an error.
- A claim whose proofs all use `sorry` is an error.
- When no proof is accepted and a proof without `sorry` uses another axiom, the claim is also an error.

`proof pending` and `proof external` differ when there is no proof. `external` declares that a theorem outside the model proves the claim. `pending` declares that the proof is not finished yet.

## JSON output

The `#saniwa_ir` command takes a path as a string and writes a JSON file there. The file has three arrays: `fns` for rules, `actions` for actions, and `invariants` for invariants. The steps of a transition appear inside each action that runs it. The content of a basis is embedded where the model refers to it.

This JSON is different from the `saniwa.ir` format that [Intermediate representation](ir.md) defines. It has no `format` or `version` key, and its key names and node kinds differ. [Limitations](limitations.md) lists the models that the command rejects and what the output leaves out.
