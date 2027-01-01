# 規則の根拠

[English](../bases.md) | 日本語

## 根拠とは

根拠は、モデルがそのように振る舞う理由の記録です。根拠には ID・題名・1つ以上の項目があります。各項目は、標準仕様の要件か設計判断を参照します。

```text
basis bases/shelf
  "Only a copy on the shelf can be lent"
  applies library/loan/shelf
```

要件の ID と設計判断の ID は、モデルが参照する前に宣言します。`[bases/shelf]` のような印は、根拠をモデルの一部に紐付けます。印に書くすべての ID には、`basis` の宣言が必要です。宣言した `basis` は、すべて使う必要があります。

## 規則で印を書ける場所

印は規則の見出しの後に書けます。この場合、印の対象は規則全体です。

```text
rule onShelf (book : Book) : Bool [bases/shelf]
  "Reports whether the copy is on the shelf"
  book.state = OnShelf
```

印は `require` の失敗値の後にも書けます。この場合は条件全体が対象になります。

```text
rule wholeCondition (first : Bool) (second : Bool) : Bool or LendError
  "Marks the whole condition"
  require first and second
    else NotAvailable [bases/shelf]
  ok true
```

印を付けた括弧は、式の一部を対象にします。

```text
rule partOfAnd (first : Bool) (second : Bool) : Bool or LendError
  "Marks one side of and"
  require (first [bases/shelf]) and second
    else NotAvailable
  ok true
```

印は `if` の条件の後にも書けます。`match` の各場合の結果や、規則の本体となる式の後にも書けます。

```text
rule markedCase (book : Book) : Bool
  "Marks the result of a case"
  match book.state
    OnShelf => true [bases/shelf]
    Lent(_) => false
```

## 根拠を持つ規則の呼び出し

規則が根拠を持つのは、その規則自身の宣言に印が1つ以上ある場合です。そのような規則の呼び出しは、条件に根拠を与えます。

```text
rule calledRule (book : Book) : Bool or LendError
  "Calls a rule that has a basis"
  require onShelf(book)
    else NotAvailable
  ok true
```

数えられるのは、直接呼び出した規則だけです。規則 `A` に自身の印がなく、`A` が `onShelf` を呼び出しているとします。この場合、`A` の呼び出しは条件に根拠を与えません。

## `require` が条件を受理する基準

`require` のすべての条件には、根拠が必要です。DSL は、条件のどこかに根拠が1つあれば受理します。根拠は次のどれでもかまいません。

- 失敗値の後の印
- 条件の一部に付けた印
- 条件のどこかにある、根拠を持つ規則の呼び出し

条件にどれもない場合、DSL はエラーを報告します。

## DSL が検出しないもの

**根拠のある条件とない条件を1行でつなぐと、DSL は根拠の不足を検出しません。** 次の規則は受理されます。ところが、貸し出しを断られた会員が借りられない理由はどこにも説明されていません。

```text
rule lendableJoined (book : Book) (refused : Bool) : Book or LendError
  "Checks both conditions on one line"
  require onShelf(book) and not refused
    else NotAvailable
  ok (book)
```

## 部分ごとの検査

個別の検査が必要な部分ごとに、`require` を1つずつ書きます。そうすると、DSL は各行を検査します。次の規則は拒否され、エラーは `require not refused` を指します。

```text
rule lendableSplit (book : Book) (refused : Bool) : Book or LendError
  "Checks each condition on its own line"
  require onShelf(book)
    else NotAvailable
  require not refused
    else NotAvailable
  ok (book)
```

不足している根拠を2行目に加えます。

```text
rule lendableSplit (book : Book) (refused : Bool) : Book or LendError
  "Checks each condition on its own line"
  require onShelf(book)
    else NotAvailable
  require not refused
    else NotAvailable [bases/limit]
  ok (book)
```

2つの行は同じ失敗を返すので、結果は `require onShelf(book) and not refused` と同じです。これは `and` でつないだ条件に当てはまります。`or` でつないだ条件は分割しないでください。
