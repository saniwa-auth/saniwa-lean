# 語彙の宣言

[English](../vocabulary.md) | 日本語

この文書では、モデルで型・固定値・外部関数・状態を宣言する方法を説明します。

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

Lean は URI の構文を定義していません。そのため `uri` を持つ型の `wellFormed` は `opaque` な関数を呼び出し、証明はその関数を評価できません。空の値が URI になることはありません。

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

## 外部関数

外部関数は、モデルが定義せずに利用する関数です。ダイジェスト関数とパーサーがその例です。モデルはシグネチャを宣言し、証明はすべての実装を対象にします。

外部関数は、状態も設定も読みません。引数が同じなら、結果は常に同じです。

### 宣言

```text
external sha256 (input : CodeVerifier) : CodeChallenge [digest/sha256]
  "Computes the SHA-256 digest"

external parseClient (id : ClientId) : ClientParts or ParseError [client/contract]
  "Splits a client identifier into its parts"

rule verifies (verifier : CodeVerifier) (challenge : CodeChallenge) : Bool
  "Reports whether the verifier matches the challenge"
  sha256(verifier) = challenge

rule hostedAt (id : ClientId) (host : HostName) : Bool
  "Reports whether the client is hosted at the host"
  match parseClient(id)
    ok(parts) => parts.host = host
    Malformed => false
```

- 宣言には、1つ以上の引数と[根拠](#根拠)と要約が必要です。
- 結果は、型か `T or E` です。`E` には、名前を持つ型を指定します。
- 引数には条件を付けられません。
- シグネチャには、イベントと `World` を含められません。
- 定数・choices・初期状態の値は、外部関数を使えません。これらの値は固定されるからです。

### 生成される定義

各外部関数は、`run` というフィールドを1つ持つ型クラスになります。

```lean
class Saniwa.Model.sha256.External where
  run : CodeVerifier → CodeChallenge
```

外部関数を直接または他の定義を介して使う定義は、その型クラスをインスタンス引数に取ります。ほかの定義は変わりません。インスタンス引数は、関数の名前の順に並びます。

```lean
Subject.verifies [Saniwa.Model.sha256.External] :
  CodeVerifier → CodeChallenge → Bool
```

saniwa-lean はインスタンスを宣言しません。

### 外部関数を使う主張

主張の対象は、その主張が使う関数のすべての実装です。

```text
claim "A matching challenge is the digest of the verifier"
  premise verifies(verifier, challenge)
  conclusion sha256(verifier) = challenge
  proof external
```

命題は `∀ [Saniwa.Model.sha256.External]` で始まります。証明では、`intro _` でインスタンスを導入します。

```lean
theorem matchingIsDigest :
    Claim.«A matching challenge is the digest of the verifier» := by
  intro _ verifier challenge matching
  simpa [Subject.verifies] using matching
```

### テストと反例

テストは、定義を実行するためのインスタンスを与えます。2つのモジュールが同じ名前を生成しないように、インスタンスには名前を付けます。

```lean
instance testDigest : Saniwa.Model.sha256.External :=
  ⟨fun verifier => ⟨"digest of " ++ verifier.value⟩⟩

#guard Subject.verifies ⟨"abc"⟩ ⟨"digest of abc"⟩
```

性質がすべての実装では成り立たないことを示すには、定理の中で実装を選びます。

```lean
theorem someDigestRejects :
    ∃ (impl : Saniwa.Model.sha256.External) (verifier : Saniwa.Model.CodeVerifier),
      @Subject.verifies impl verifier ⟨"fixed"⟩ = false :=
  ⟨⟨fun _ => ⟨"other"⟩⟩, ⟨"abc"⟩, by decide⟩
```

不変条件が破れることも、同じ方法で示せます。不変条件を満たす状態を与え、そのインスタンスで状態遷移を実行します。そして、新しい状態が不変条件を満たさないことを確認します。

### イベントと履歴

イベントは、`rule` がそのイベントを返したことの証明を持ちます。その `rule` が外部関数を使う場合、証明は外部関数の1つの実装に関するものです。そのため、イベントの型も同じインスタンス引数を取ります。

- ある実装で作成したイベントは、別の実装に対する型の値ではありません。
- `Subject.History` は、列挙するすべてのイベントの引数を取ります。
- `World` は引数を取りません。状態はイベントを含められないからです。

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

`text` の型の文字列は、`charset` と `length` の条件を満たす必要があります。空の文字列は「値がない」ことを表すので、条件は適用されません。文字列の URI の構文は検査されません。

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
- `external`
- 1つ以上の条件を持つ `text` の型

`identifier`・`enum`・`union`・`record`・`choices` と条件のない `text` の型では、根拠を省略できます。

## 予約された名前

- `World`・`Int`・`Bool`・`Option` は、型の名前にできません。
- `initial` は、状態変数の名前にできません。
- 場合やフィールドには、`mk` や `ofNat` のように Lean が生成する名前を使えません。
- Lean のキーワードを場合や状態変数の名前にするには、`«open»` のように書きます。

## 中間表現

`#saniwa_model` は、[中間表現](../ir.md)を書き出すコマンドです。宣言した型・定数・choices・外部関数・状態・出典も出力に含まれます。コマンドの説明とエラーになる場合は[モデルの書き出し](../ir.md#writing-a-model)にまとめています。このコマンドのモデルは、すべての語彙を宣言します。Lean で手書きした型や値は使えません。

古いコマンドの `#saniwa_ir` は、別の形式で書き出します。宣言した型・定数・choices・外部関数・状態は、まだ出力に含まれません。コマンドは、出力に含めないこれらの種類の宣言の一覧を表示します。外部関数の呼び出しは、呼び出しとして出力されます。

`rule`・`action`・`invariant` が定数・choices・文字列・`{...}` で書いた Map を使うと、`#saniwa_ir` はエラーになります。これらの値は、まだ出力で表現できません。
