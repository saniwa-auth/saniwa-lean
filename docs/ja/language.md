# 仕様記述言語

[English](../language.md) | 日本語

この文書では、saniwa-lean のモデルに書ける宣言とモデルに対する検査を説明します。モデルから生成される Lean の定義と出力も分かります。

## モデルの構成

モデルは、通常の Lean で書いた定義も利用できます。

- 型・状態・外部関数: これらは saniwa-lean の構文で宣言できます。モデルは、手書きの定義も併用できます。手書きの方法は[制限事項](limitations.md)にまとめています。
- 宣言: saniwa-lean の構文で記述します。
- 証明: Lean の定理として記述します。

## 宣言の種類

モデルには、型・`const`・`choices`・`external`・`state` の宣言も書けます。詳しくは[語彙の宣言](vocabulary.md)を参照してください。

### 振る舞いの宣言

- `rule`: 状態を読まない関数です。本体は、式か `match` で記述します。`require` で条件を順に確認してから `ok` で結果を返す形も使えます。戻り値の型に `or` を付けた `rule` は、失敗を返せます。`records` を付けると、失敗時にイベントを記録できます。引数には `where` で条件を付けられます。
- `transition`: 名前を持つ状態遷移です。状態変数の読み取りと更新を記述します。`run` は別の `transition` を実行する文です。呼び出される側が `also(...)` を書いた位置には、呼び出し側が `also` で更新を追加できます。次の場合、遷移は起こりません。
  - `require` の条件が偽である。
  - `disabled` に到達する。
  - `let x = m[k]` で読む Map にキーがない。
  - `run` で実行する `transition` が起こらない。
- `action`: システムの1ステップです。`pick` と `generate` は、集合から入力を選びます。システム自身が作る値には `generate` を使います。`no response` は、応答を返さない理由の記録です。`action` は、`transition` と同じ場合には起こりません。`pick` や `generate` の値が集合にない場合も同様です。
- `attacker action`: 攻撃者が実行できるステップです。
- `event`: 起きたことを表すレコードの型です。`from` には、そのイベントを作成できる唯一の `rule` を指定します。
- `on`: `apply` でイベントを適用したときの状態の変化を記述します。`apply` を使えるのは `transition` だけで、`also` で追加する更新の中では使えません。
- `history`: 適用したイベントを履歴に残すイベントの型を列挙します。
- `group`: 複数の状態変数にまとめて名前を付けます。この名前は `unchanged` で使えます。

図書館のテストモデル `Tests/Models/Library.lean` は、イベントとそれを作成する規則を次のように宣言しています。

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

### 性質の宣言

- `invariant`: 状態と履歴に関する条件です。根拠の ID を必ず指定します。宣言しただけでは証明されません。証明の方法は[不変条件](invariants.md)で説明しています。
- `claim`: 前提が成り立てば結論も成り立つという主張です。呼び出しの引数や状態の Map のキーに書いた未定義の名前は、変数になります。主張の対象は、変数のすべての値です。状態を読む主張は、すべての状態も対象にします。各主張には `proof pending` か `proof external` を指定します。

```lean
claim "A book that is not on the shelf is not available"
  premise not isOnShelf(book)
  conclusion available(book) is error
  proof external
```

### 出典と根拠の宣言

- `actor`: 要件が適用される主体です。
- `document`: 出典の文書です。版・日付・状態・URL を記録します。
- `requirement`: 文書の要件です。節・水準・主体・条件・引用文を記録します。
- `design_decision`: モデルの作者による設計判断とその理由です。
- `basis`: モデルの一部を裏付ける要件と設計判断の組です。要件への従い方は `applies`・`partial`・`stricter` で示します。`partial` と `stricter` には、`because` で理由を書きます。設計判断は `decision` で指定します。

`[loan/limit]` のような角括弧内の ID は、モデルの一部を根拠に紐付けます。

```lean
basis loan/limit
  "A member has a limit on loans"
  stricter library/loan/limit
           because "The limit also applies to staff."
```

## 式

宣言の条件と値は、式で記述します。

- 整数: `0` から `9007199254740991` までの値を数字で書きます。加算には `+` を使います。比較には `<`・`<=`・`>`・`>=` を使います。
- 論理演算: `not`・`and`・`or`・`implies` を使えます。
- 量化: `for all x in s: ...` は、集合 `s` のすべての要素で条件が成り立つと真になります。`for some x in s: ...` は、条件が成り立つ要素が1つでもあれば真です。
- 期間: `Duration(600)` は600秒の期間です。引数には、数字で書いた値だけを指定できます。`seconds(d)` は、期間の秒数を整数で返します。
- 集合と Map: 集合は `{a, b}`、Map は `{k => v}` と書きます。`{}` は空の集合か空の Map です。どちらになるかは、その位置で必要な型によって決まります。Map のキーの重複がエラーになるのは、2つのキーの書き方が同じ場合だけです。括弧と印の有無は、書き方の違いに含めません。エラーにならない重複では、後に書いた値が使われます。
- 文字列リテラル: `"staff"` は、`identifier` の型か `text` の型の値です。詳しくは[語彙の宣言](vocabulary.md#文字列リテラル)を参照してください。
- 場合の判定: `e is Lent(x) where c` は、`e` が `Lent` でその値 `x` が条件 `c` を満たすと真になります。`Option` には `is Some(x) where` を使います。
- 成功と失敗: `match` は、値を `ok(x)` と `error(e)` に分けます。対象は、`or` を付けて宣言した `rule` と外部関数の結果です。`Except` を返す手書きの外部関数の値も対象です。`error(e)` の代わりに、失敗の型のすべての場合を列挙することもできます。2つの書き方は混在できません。`transition` と `action` では、`ok x =>` と `error e =>` の形で書きます。

`Duration`・`seconds`・`Some`・`keys`・`put`・`happened` は組み込みの名前です。これらは宣言の名前に使えません。ただし、`duration` の型の名前は `Duration` にします。`enum` と `union` の場合にも、これらの名前を付けられます。

次の規則は `Tests/Models/Expressions.lean` からの引用です。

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

Map の書き方は、`Tests/Models/Expressions/Maps.lean` の次の規則が例になります。

```lean
rule dueTable (first : MemberId) (second : MemberId) : Map MemberId Int
  "Builds a table of due times"
  {first => 1, second => 2}
```

## モデルの読み込み

モデルは、ファイルから読み込むか Lean のファイルに直接記述します。

### `load_model` による読み込み

`load_model` は、モデルのファイルを読み込むコマンドです。パスは、コマンドを書いたファイルからの相対パスです。`Tests/Load.lean` は図書館のモデルを次のように読み込んでいます。

```lean
load_model "Models/Library.lean"
```

モデルのファイルには次の条件があります。

- 最初の import は `import Saniwa.Syntax` にします。
- ほかの import には、読み込み済みのモジュールを指定します。
- 記述できるのは宣言だけです。通常の Lean のコードは記述できません。

### Lean のファイルへの直接の記述

`Saniwa.Syntax` を import したファイルには、宣言を直接記述できます。同じファイルに通常の Lean のコードも記述できます。

### 宣言の順序

次に示す例外を除いて、宣言はどの順序でも書けます。宣言は、後で宣言する `rule` を呼び出せます。

`load_model` は先にファイル全体を読むので、モデルのファイル内の順序は自由です。宣言を含む Lean のファイルは、上から順に読まれます。エディタでモデルのファイルを開いた場合も同じです。この場合は、次の順序を守ります。

- 出典の宣言は、参照する側より前に置きます。
- 定数や状態変数を呼び出しの引数や状態の Map のキーに使う主張より前に、その定数や状態変数を宣言します。そうしない場合、saniwa-lean は後の宣言でエラーを報告します。詳しくは[語彙の宣言](vocabulary.md#主張)を参照してください。

## モデルの検査

### 引数の条件の証明

`where` の条件を持つ `rule` の呼び出しでは、条件が成り立つことを saniwa-lean が自動で証明します。証明には `assumption`・`simp_all`・`grind` をこの順に試します。先行する `require` の条件も利用できます。呼び出しを囲む `if` と `match` の条件も同様です。使うタクティクは、オプション `saniwa.obligation` で指定できます。条件を証明できない呼び出しは、エラーになります。

`rule lend` は `book.state = OnShelf` を条件にしています。この規則を呼び出す `transition` は、先に条件を確認します。

```lean
      require book.state = OnShelf
      match lend(book, bookId, loanId, clock, checked)
```

### イベントの作成元の制限

イベントの値を記述できるのは、`from` で指定した `rule` だけです。生成される Lean の型は、非公開のコンストラクタを持ちます。値がその `rule` の戻り値であることの証明も保持します。

### 根拠の過不足

次の場合はエラーになります。

- 角括弧内の ID に対応する `basis` がない。
- 宣言した `basis` が、どの角括弧内の ID からも参照されていない。
- `rule` の `require` に根拠が1つもない。
- `const`・`external`・`duration` の型・条件を持つ `text` の型に根拠がない。
- `basis` が指定する要件や設計判断の ID が未知である。

`require` のどこかに根拠が1つあれば、条件は受理されます。印を書ける場所と根拠になるものは、[規則の根拠](bases.md)で説明しています。

ID は `requirement` や `design_decision` で宣言します。宣言のない ID を使う場合は、モデルを読み込む前に Lean 側で登録します。登録には `register_requirement_ids` か `register_decision_ids` を使います。

### 出典の検査

- 文書の日付は、実在する日を `YYYY-MM-DD` の形式で指定します。
- 要件の ID は、宣言済みの文書の ID で始めます。
- `keywords none` の文書の要件は、水準を `none` にします。
- `under` で指定する親は、同じ文書の宣言済みの要件です。親の連なりは循環できません。
- 要件の主体は、宣言済みの `actor` か `unspecified` にします。
- `relates` には、既知の要件の ID を重複なく列挙します。
- 空の文字列と ID の重複はエラーです。

### その他の検査

名前や型の誤りはエラーになります。`match` はすべての場合を網羅する必要があります。1つの経路で同じ状態変数を2回更新することはできません。`on` では、すべての状態変数を更新するか `unchanged` に列挙します。

## 生成される Lean の定義

ほとんどの宣言の名前は、`Subject` 名前空間の名前になります。たとえば `rule lend` からは `Subject.lend` が生成されます。

- `rule`: 関数です。`where` の条件は、証明を受け取る引数になります。
- `event`: レコード型です。`Subject.BookLent.Data` のような、フィールドだけを持つ型も生成されます。
- `transition` と `action`: 状態 `Saniwa.Model.World` を受け取り、次の状態を `Option` で返す関数です。操作が起こらない場合の結果は `none` です。イベントを適用する操作は、履歴 `Subject.History` も受け取って返します。
- `invariant`: `Bool` を返す関数です。
- `claim`: `Claim` 名前空間の命題です。
- `history`: 構造体 `Subject.History` です。
- `on`: 状態を更新する関数です。`Subject.BookLent.apply` がその例です。
- `group`・`basis`・出典の宣言: 定義は生成されません。

次の宣言の定義は、`Saniwa.Model` 名前空間に生成されます。

- 型の宣言: 同じ名前の Lean の型です。`text` の型には、関数 `wellFormed` も生成されます。
- `const` と `choices`: 定義です。
- `state`: 型 `World` と初期状態 `World.initial` です。
- `external`: 型クラス `Saniwa.Model.<名前>.External` です。外部関数を使う定義は、そのインスタンスを引数に取ります。詳しくは[語彙の宣言](vocabulary.md#生成される定義)を参照してください。

`Saniwa/Lemmas.lean` には、生成される定義が使う集合・Map・期間の補題があります。`import Saniwa.Lemmas` で利用します。

## 主張の証明の確認

`#check_claims` は、型が主張の命題である定理を探すコマンドです。検索の対象は、現在のファイルと import したモジュールです。上の主張の証明は、`Claim.«A book that is not on the shelf is not available»` 型の定理です。

結果は次のとおりです。

- `proved`: `propext`・`Quot.sound`・`Classical.choice` 以外の公理を使わない証明があります。
- `not proved`: `proof pending` の主張に証明がありません。情報として表示されます。
- 証明のない `proof external` の主張は、エラーになります。
- 見つかった証明がすべて `sorry` を使う主張は、エラーになります。
- 受け付けられる証明がなく、`sorry` を使わない証明がほかの公理を使う場合もエラーです。

`proof pending` と `proof external` の違いは、証明がない場合の扱いです。`external` は、モデルの外の定理が主張を証明するという宣言です。`pending` は、証明が未完成であるという宣言です。

## JSON の出力

`#saniwa_model` は、モデルを `saniwa.ir` 形式で書き出すコマンドです。この形式は[中間表現](../ir.md)が定義します。コマンドの詳しい説明は[モデルの書き出し](../ir.md#writing-a-model)を参照してください。

```lean
#saniwa_model "lending.json"
```

古いコマンドの `#saniwa_ir` は、文字列で指定したパスに JSON ファイルを書き出します。ファイルは `fns`・`actions`・`invariants` の3つの配列を持ちます。それぞれ `rule`・`action`・`invariant` を表します。`transition` の手順は、その `transition` を実行する `action` の中に展開されます。根拠の内容は、モデルが参照する位置に埋め込まれます。

この JSON は、`saniwa.ir` 形式とは別のものです。`format` と `version` のキーがなく、キーの名前やノードの種類も異なります。コマンドがエラーにするモデルと出力に含まれない内容は、[制限事項](limitations.md)を参照してください。
