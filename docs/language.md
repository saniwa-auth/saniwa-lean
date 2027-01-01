# Specification language

English | [日本語](ja/language.md)

This page describes what you can declare in a saniwa-lean model and how the language checks it. It also shows what Lean receives from a model.

## Parts of a model

A model can also use definitions written in ordinary Lean.

- Types, state and external functions: you can declare them in the syntax of saniwa-lean. A model can also use handwritten definitions. [Limitations](limitations.md) explains how to write them.
- Declarations: you write them in the syntax of saniwa-lean.
- Proofs: you write them as Lean theorems.

## Declarations

A model can declare types and `state` as well as `const`, `choices` and `external`. [Vocabulary declarations](vocabulary.md) explains them.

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
- `on`: how the state changes when an event is applied with `apply`. `apply` is allowed only in a `transition`, and not in the additional updates of `also`.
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

- `invariant`: a condition on the state and the history. It must have the ID of a basis. Declaring it does not prove it. [Invariants](invariants.md) explains how to prove it.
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

An ID in brackets, such as `[loan/limit]`, links a part of a model to a basis.

```lean
basis loan/limit
  "A member has a limit on loans"
  stricter library/loan/limit
           because "The limit also applies to staff."
```

## Expressions

Declarations write their conditions and values as expressions.

- Whole numbers: write them in digits, from `0` to `9007199254740991`. `+` adds, and `<`, `<=`, `>` and `>=` compare.
- Boolean operators: `not`, `and`, `or` and `implies`.
- Quantifiers: `for all x in s: ...` is true when the condition holds for every member of the set `s`. `for some x in s: ...` is true when it holds for at least one member.
- Durations: `Duration(600)` is a duration of 600 seconds, and it takes only a number written in digits. `seconds(d)` gives the seconds of a duration as a whole number.
- Sets and maps: `{a, b}` is a set, and `{k => v}` is a map. `{}` is an empty set or an empty map, as the type at that position requires. A duplicate key in a map is an error only when both keys are written the same way, ignoring parentheses and marks. Otherwise the later value is used.
- String literals: `"staff"` is a value of an `identifier` type or a `text` type. [Vocabulary declarations](vocabulary.md#string-literals) explains them.
- Case tests: `e is Lent(x) where c` is true when `e` is `Lent` and the condition `c` holds for its value `x`. Use `is Some(x) where` for an `Option`.
- Success and failure: `match` splits a value into `ok(x)` and `error(e)`. Such a value comes from a rule or an external function that is declared with `or`. It also comes from a handwritten external function that returns `Except`. Instead of `error(e)`, you can list every case of the failure type, but you cannot mix the two forms. In a `transition` or an `action`, write `ok x =>` and `error e =>`.

`Duration`, `seconds`, `Some`, `keys`, `put` and `happened` are provided names. A declaration cannot use them as its name, except that a `duration` type must be named `Duration`. A case of an `enum` or a `union` can also have one of these names.

The following rules are from `Tests/Models/Expressions.lean`.

```lean
rule longLifetime (lifetime : Duration) : Bool
  "Reports whether a lifetime is at least ten minutes"
  seconds(lifetime) >= seconds(Duration(600)) or lifetime = Duration(0)
```

```lean
rule wanted (lost : Set BookId) (bookId : BookId) : Bool
  "Reports whether some lost copy is the wanted one"
  for some book in lost: book = bookId
```

```lean
rule eitherMember (member : MemberId) (first : MemberId) (second : MemberId) : Bool
  "Reports whether the member is one of two"
  member in {first, second}
```

```lean
rule holdsLoan (book : Book) (loanId : LoanId) : Bool
  "Reports whether the copy is lent under the loan"
  book.state is Lent(loan) where loan = loanId
```

```lean
rule lentAnyway (book : Book) (refused : Bool) : Bool
  "Reports whether lending fails only because of the limit"
  match lendable(book, refused)
    ok(free) => free.state = OnShelf [expressions/shelf]
    error(failure) => failure = LimitReached [expressions/limit]
```

A map is written as in this rule from `Tests/Models/Expressions/Maps.lean`.

```lean
rule dueTable (first : MemberId) (second : MemberId) : Map MemberId Int
  "Builds a table of due times"
  {first => 1, second => 2}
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

You can write declarations in any order with the exceptions below. A declaration can call a rule that is declared later.

`load_model` reads the whole file first, so the order in a model file does not matter. A Lean file that contains declarations is read from top to bottom. This also applies when you open a model file in an editor. In this case, follow these rules.

- Put a source declaration before the declarations that refer to it.
- Declare a constant or a state variable before any claim that passes it to a call or uses it as a key of a state map. Otherwise saniwa-lean reports an error at the later declaration. [Vocabulary declarations](vocabulary.md#claims) explains this case.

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
- A `require` step of a rule has no basis at all.
- A `const` or `external` declaration, a `duration` type or a `text` type with a condition has no basis.
- A `basis` names an unknown requirement or design decision ID.

One basis anywhere in a `require` step is enough. [Bases of rules](bases.md) explains where to write an ID and what counts as a basis.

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

The names of most declarations become names in the `Subject` namespace. For example, `rule lend` becomes `Subject.lend`.

- `rule`: a function. A `where` condition becomes a proof parameter.
- `event`: a record type. saniwa-lean also generates a type that holds only the fields, such as `Subject.BookLent.Data`.
- `transition` and `action`: a function that takes the state, `Saniwa.Model.World`, and returns the next state as an `Option`. The result is `none` when the operation does not happen. An operation that applies events also takes and returns the history, `Subject.History`.
- `invariant`: a function that returns a `Bool`.
- `claim`: a proposition in the `Claim` namespace.
- `history`: the structure `Subject.History`.
- `on`: a function that updates the state, such as `Subject.BookLent.apply`.
- `group`, `basis` and source declarations: no definition.

The following declarations generate definitions in the `Saniwa.Model` namespace.

- Type declarations: a Lean type with the same name. A `text` type also gets the function `wellFormed`.
- `const` and `choices`: a definition.
- `state`: the type `World` and the initial state `World.initial`.
- `external`: the type class `Saniwa.Model.<name>.External`. A definition that uses the function takes an instance of this class as an argument. [Vocabulary declarations](vocabulary.md#generated-definitions) explains it.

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

The `#saniwa_model` command writes a model in the `saniwa.ir` format, which [Intermediate representation](ir.md) defines. [Writing a model](ir.md#writing-a-model) describes the command.

```lean
#saniwa_model "lending.json"
```

The older `#saniwa_ir` command takes a path as a string and writes a JSON file there. The file has three arrays: `fns` for rules, `actions` for actions, and `invariants` for invariants. The steps of a transition appear inside each action that runs it. The content of a basis is embedded where the model refers to it.

This JSON is different from the `saniwa.ir` format. It has no `format` or `version` key, and its key names and node kinds differ. [Limitations](limitations.md) lists the models that the command rejects and what the output leaves out.
