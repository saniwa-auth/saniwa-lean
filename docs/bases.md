# Bases of rules

English | [日本語](ja/bases.md)

## What a basis is

A basis records why a model behaves as it does. A basis has an ID, a title, and one or more items. An item refers to a requirement of a standard or to a design decision.

```text
basis bases/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf
```

The requirement IDs and decision IDs must be declared before the model refers to them. A mark such as `[bases/shelf]` attaches a basis to a part of a model. Every ID in a mark needs a `basis` declaration, and every `basis` declaration must be used.

## Where a rule can have a mark

A mark can follow the header of a rule. It then covers the whole rule.

```text
rule onShelf (book : Book) : Bool [bases/shelf]
  "Reports whether the copy is on the shelf"
  book.state = OnShelf
```

A mark can follow the failure value of a `require`. It then covers the whole condition.

```text
rule wholeCondition (first : Bool) (second : Bool) : Bool or LendError
  "Marks the whole condition"
  require first and second
    else NotAvailable [bases/shelf]
  ok true
```

Parentheses with a mark cover a part of an expression.

```text
rule partOfAnd (first : Bool) (second : Bool) : Bool or LendError
  "Marks one side of and"
  require (first [bases/shelf]) and second
    else NotAvailable
  ok true
```

A mark can also follow the condition of an `if`, the result of a `match` case, and the expression that forms the body of a rule.

```text
rule markedCase (book : Book) : Bool
  "Marks the result of a case"
  match book.state
    OnShelf => true [bases/shelf]
    Lent(_) => false
```

## Calls to a rule that has a basis

A rule has a basis when its own declaration contains at least one mark. A call to such a rule gives a condition a basis.

```text
rule calledRule (book : Book) : Bool or LendError
  "Calls a rule that has a basis"
  require onShelf(book)
    else NotAvailable
  ok true
```

Only the called rule counts. Suppose that rule `A` has no mark of its own and calls `onShelf`. A call to `A` does not give a condition a basis.

## When `require` accepts a condition

Every condition of a `require` needs a basis. The DSL accepts a condition when it finds one basis anywhere in it. The basis can be any of the following.

- A mark after the failure value
- A mark on a part of the condition
- A call, anywhere in the condition, to a rule that has a basis

The DSL reports an error when the condition has none of these.

## What the DSL does not detect

**The DSL does not detect a missing basis when one line joins a condition that has a basis and a condition that has none.** The following rule is accepted, although nothing explains why a refused member cannot borrow.

```text
rule lendableJoined (book : Book) (refused : Bool) : Book or LendError
  "Checks both conditions on one line"
  require onShelf(book) and not refused
    else NotAvailable
  ok (book)
```

## Check each part separately

Write one `require` for each part that needs its own check. The DSL then checks each line. The following rule is rejected, and the error points to `require not refused`.

```text
rule lendableSplit (book : Book) (refused : Bool) : Book or LendError
  "Checks each condition on its own line"
  require onShelf(book)
    else NotAvailable
  require not refused
    else NotAvailable
  ok (book)
```

Add the missing basis to the second line.

```text
rule lendableSplit (book : Book) (refused : Bool) : Book or LendError
  "Checks each condition on its own line"
  require onShelf(book)
    else NotAvailable
  require not refused
    else NotAvailable [bases/limit]
  ok (book)
```

The two lines return the same result as `require onShelf(book) and not refused`, because both lines return the same failure. This holds for conditions that `and` joins. Do not split conditions that `or` joins.
