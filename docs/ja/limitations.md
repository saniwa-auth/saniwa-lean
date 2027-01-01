# 制限事項

[English](../limitations.md) | 日本語

この文書では、saniwa-lean がまだ対応していないことを説明します。扱うのは、プロジェクトの対応範囲・言語・検査・出力の制限です。

## 対応範囲

- 動作する OpenID Provider はなく、そのコード生成もありません。
- OpenID Connect と OAuth の標準仕様に基づく規則は、リポジトリにありません。これらのプロトコルに関する証明もありません。
- この言語は開発中であり、構文が変わる可能性があります。

## 言語の制限

### 通常の Lean で書く定義

外部関数は、saniwa-lean の構文では宣言できません。外部関数は通常の Lean で `Saniwa.Model` 名前空間に定義し、モデルより前に import します。

型と状態は、saniwa-lean の構文で宣言できます。型と状態は、同じ名前空間に手書きすることもできます。ただし `World` は、`state` の宣言か手書きのどちらか一方だけです。

手書きの定義には、次の規則があります。

- 型: `structure` か `inductive` で定義します。
- 状態: 構造体 `Saniwa.Model.World` です。各フィールドが状態変数になります。
- 外部関数: `opaque` で宣言する定数です。

状態変数の型には、`Int`・`Bool`・`Option`・`Except`・`Saniwa.Model.Set`・`Saniwa.Model.Map` と `Saniwa.Model` の型を使えます。定義の例は `Tests/Vocabulary.lean` にあります。

### 存在しないキーの読み取り

`let x = m[k]` のように `let` の値そのものとして読む場合を除いて、Map にないキーを読んでもエラーになりません。`m[k]` は型の既定値を返します。型ごとの値は[語彙の宣言](vocabulary.md#存在しないキーの読み取り)にまとめています。

### 対応していない記述

- `transition` の引数には条件を付けられません。
- `where` の条件を持つ `rule` は、`action`・`invariant`・`claim`・`on` から呼び出せません。
- 再帰する宣言は記述できません。
- モデルに書ける `history` の宣言は1つだけです。
- 値を2つ以上持つコンストラクタは、`match` と `is` で扱えません。
- `records` を持つ `rule` の結果を `match` できるのは、`transition` と `action` だけです。その場合は `error` の形を使えないので、失敗の型のすべての場合を列挙します。
- 失敗の型に `ok` か `error` という名前の場合があると、その結果は `match` で扱えません。
- Map のリテラルで書き方が違う2つのキーが同じ値になっても、重複は検出されません。この場合は後に書いた値が使われます。

## 検査の制限

### 根拠の書き忘れ

1行の `require` で根拠のある条件とない条件をつなぐと、根拠の書き忘れは検出できません。詳しくは[規則の根拠](bases.md)を参照してください。

### 不変条件と主張

`invariant` は、宣言しただけでは証明されません。saniwa-lean は条件を表す定義を生成するだけで、アクションが条件を保つかは検査しません。主張の証明も自動では作成しません。

### 出典の引用文

saniwa-lean は、引用文と原文を自動で照合しません。`verified` の値は、引用文を照合したかどうかについての作者の申告です。

## 出力の制限

### `#saniwa_ir` がエラーにするモデル

次のいずれかを含むモデルでは、コマンドがエラーになります。

- `where` の条件を持つ `rule` と、それを呼び出す `rule`
- `records` を持つ `rule`
- 引数・戻り値・式にイベントの型を含む `rule`
- 実行する `transition` がイベントを適用する `action`
- `records` を持つ `rule` の結果を `match` する `action`。`run` した `transition` 内の `match` も含みます
- `happened` を使う `invariant`
- Map のリテラルを使う `rule`・`action`・`invariant`。空の Map を表す `{}` と、`action` が実行する `transition` 内のリテラルも含みます
- `const`・`choices`・文字列リテラルを使う `rule`・`action`・`invariant`。`action` が実行する `transition` 内での使用も含みます
- `actor`・`document`・`requirement`・`design_decision` の宣言

### 出力に含まれない内容

- 主張
- `event`・`on`・`history`・`group` の宣言
- 宣言した型と手書きの型の定義
- `const` と `choices` の宣言
- `state` の宣言・状態変数と初期値
- 外部関数の宣言
- どの `action` も実行しない `transition`

コマンドは出力時に、含まれない宣言の一覧を表示します。一覧の対象は、宣言した型・固定値・状態です。

### 中間表現

- モデルを[中間表現](../ir.md)の形式に変換する処理はありません。`Saniwa/Ir/` には、この形式の型定義と JSON の読み書きがあります。参照・日付・文字列の値の検査もあります。
- 形式のバージョンは `0` です。バージョン番号を変えずに形式が変わる可能性があります。
