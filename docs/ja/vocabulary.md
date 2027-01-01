# 語彙の宣言

[English](../vocabulary.md) | 日本語

この文書では、モデルで型・固定値・状態を宣言する方法を説明します。

## 概要

モデルの `rule`・`transition`・`action`・`invariant`・`claim` は、モデルが宣言した名前を使います。これらの宣言はどの順序でも書けます。例外は1つだけで、[主張](#主張)の節で説明します。出典の宣言には別の規則があり、[仕様記述言語](language.md#宣言の順序)で説明しています。

モデルは、Lean で書いた型と値も利用できます。宣言した名前と手書きの名前は、`Saniwa.Model` 名前空間を共有します。そのため、すでに存在する名前は宣言できません。

## 例

次の宣言は、読者が借りる蔵書を記述します。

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

`[catalogue/default]` は[根拠](#根拠)を指定します。根拠は、モデルがその定数を宣言する理由の記録です。

## 型

型の宣言は6種類あります。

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

- `identifier` は、中身を解釈しない文字列です。
- `text` は、条件を付けられる文字列です。
- `enum` は、値を持たない場合の一覧です。
- `union` は、場合の一覧です。各場合が持つ値は、最大で1つです。
- `record` は、名前を持つフィールドの一覧です。
- `duration` は、時間の長さです。この型の名前は `Duration` にする必要があります。

型は、直接にも他の型を介しても自分自身を参照できません。型はイベントを含められません。

型を書く場所では、`Int`・`Bool`・型の名前・`Option T`・`Set T`・`Map K V` を使えます。これらの型は括弧でまとめられます。

場合の名前には、`Some`・`keys`・`Duration` のような組み込みの語も使えます。その `enum` か `union` が必要な位置では、この名前は場合を表します。

### `text` の型の条件

`text` の型には、`charset`・`length`・`uri` の条件を付けられます。各条件を書けるのは1回までです。

- `charset` は、`ascii`・`base64url`・`unreserved`・`text`・`multilineText` のどれかです。これらの文字集合は[中間表現](../ir.md)が定義します。
- `length a..b` は、Unicode のスカラー値の数を条件にします。両端の値は範囲に含まれます。
- `uri` は、値が URI であることを要求します。

すべての `text` の型 `T` には、関数 `T.wellFormed` があります。この関数は、外部から来た値が条件を満たすかを検査します。

URI は、RFC 3986 の第3節の `URI` の構文規則に従います。scheme が必須なので、相対参照は URI ではありません。fragment は書けます。`wellFormed` は通常の定義なので、証明で評価できます。空の値が URI になることはありません。

## 定数と choices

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

`const` は、モデルが固定する値です。`choices` は、検証で使う値の候補を列挙します。

定数と choices の値は、閉じた式です。この式は、ローカル変数や状態を読めません。この式は、他の定数と choices を使えます。この式は、引数に条件のない `rule` も呼び出せます。

引数に条件を持つ `rule` にも、定数を渡せます。定数の値が条件を満たすと、呼び出しは受理されます。

値は次の形で書けます。

- `600` のような整数
- `Duration(600)` のような期間
- `{a, b}` のような集合
- `{k => v}` のような Map
- 空の集合か空の Map を表す `{}`

## 状態

```text
state
  clock : Int = 0
  copies : Map CopyId CopyState = {}
  readers : Set ReaderId = {"ann"}
  latest : Option CopyId = None
```

`state` ブロックは、型 `World` と初期状態 `World.initial` を定義します。すべての状態変数には初期値が必要です。初期値には、前の節で説明した値を書きます。

モデルが持つのは、1つの `state` ブロックか手書きの `World` のどちらかです。

## 文字列リテラル

`"staff"` のような文字列は、`identifier` の型か `text` の型の値です。文字列の型は、書いた位置で決まります。`reader = "staff"` と `"staff" = reader` では、`reader` の型が文字列の型を決めます。`"a" = "b"` は、どちらの側の型も分からないので無効です。

`text` の型の文字列は、`charset`・`length`・`uri` の条件を満たす必要があります。空の文字列は「値がない」ことを表すので、条件は適用されません。

## 存在しないキーの読み取り

Map `m` にキー `k` がなくても、`m[k]` は値を返します。返る値は、Map の値の型だけで決まります。

| 型 | 値 |
|---|---|
| `enum`, `union` | 最初の場合 |
| `Int`, `Duration` | ゼロ |
| `Bool` | `false` |
| `identifier`, `text` | 空の文字列 |
| `Option` | `None` |
| `Set`, `Map` | 空 |

次の3つの型には補足が必要です。

- `union` の最初の場合は、値を持つことがあります。このとき `union` の既定値が持つ値は、その値の型の既定値です。
- `record` の各フィールドは、その型の既定値を持ちます。
- 手書きの型の既定値は、その型の `Inhabited` インスタンスで決まります。

`let x = m[k]` の動作は異なります。Map にキーがない場合、操作は起こりません。

## 主張

主張が `rule`・`transition`・外部関数に渡す名前は、その主張の変数になることがあります。状態の Map のキーに書いた名前も同様です。たとえばモデルが `copy` という定数も状態変数も宣言していなければ、`isAvailable(copy)` の `copy` は変数です。

`load_model` は先にファイル全体を読むので、順序は自由です。宣言を含む Lean のファイルは、上から順に読まれます。エディタでモデルのファイルを開いた場合も同じです。定数や状態変数をこれらの位置で使う主張より前に、その定数や状態変数を宣言してください。そうしない場合、saniwa-lean は後の宣言でエラーを報告します。

## 根拠

次の宣言には根拠が必要です。

- `const`
- `duration`
- 1つ以上の条件を持つ `text` の型

`identifier`・`enum`・`union`・`record`・`choices` と条件のない `text` の型では、根拠を省略できます。

## 予約された名前

- `World`・`Int`・`Bool`・`Option` は、型の名前にできません。
- `initial` は、状態変数の名前にできません。
- 場合やフィールドには、`mk` や `ofNat` のように Lean が生成する名前を使えません。
- Lean のキーワードを場合や状態変数の名前にするには、`«open»` のように書きます。

## 中間表現

`#saniwa_ir` は、[中間表現](../ir.md)を書き出すコマンドです。宣言した型・定数・choices・状態は、まだ出力に含まれません。コマンドは、出力に含めない型・定数・choices・状態の一覧を表示します。

`rule`・`action`・`invariant` が定数・choices・文字列・`{...}` で書いた Map を使うと、コマンドはエラーになります。これらの値は、まだ出力で表現できません。
