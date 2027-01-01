# 不変条件

[English](../invariants.md) | 日本語

このページは、到達できるすべての状態でモデルの不変条件が成り立つことを証明する方法を説明します。

## 概要

`invariant` は宣言しただけでは証明されません。`Saniwa.Preservation` を import した Lean のモジュールが、証明すべき命題を生成します。同じモジュールで命題を証明し、結果を検査します。

saniwa-lean は不変条件ごとに次のことを証明します。

- 初期状態で不変条件が成り立つ。
- すべての不変条件が成り立つ状態でアクションが起こると、その後も不変条件が成り立つ。

この2つから、到達できるすべての状態で不変条件が成り立ちます。

## 使い方

```lean
import Saniwa.Preservation

load_model "Library.lean"

#model_obligations

prove_obligations

#check_model
```

この3つのコマンドは、モデルの最後の宣言より後に書きます。

### `#model_obligations`

次の宣言を生成します。

- `Obligation.<不変条件>.initial`: 初期状態で不変条件が成り立つという命題です。
- `Obligation.<不変条件>.<アクション>`: アクションが不変条件を保つという命題です。
- `Reachable`: 初期状態からアクションで到達できる状態を表す述語です。

### `prove_obligations`

各命題に汎用のタクティクを1つ試します。成功した証明は、定理 `Obligation.<不変条件>.<アクション>.proof` になります。初期状態の定理は `Obligation.<不変条件>.initial.proof` です。証明できなかった命題は一覧で表示します。この一覧はエラーではありません。

### `#check_model`

次の処理を実行します。

- [`#check_claims`](language.md#主張の証明の確認) と同じように、主張を検査します。
- モデルから命題を計算し直します。命題ごとに、型が完全に一致する定理を探します。
- `propext`・`Quot.sound`・`Classical.choice` 以外の公理を使わない証明だけを受け付けます。`sorry` を使う証明はエラーです。
- すべての命題に証明があれば、定理 `Invariant.<不変条件>` を生成して Lean のカーネルで検査します。

```lean
Invariant.borrowersAreMembers : ∀ s, Reachable s → Subject.borrowersAreMembers s = true
```

どのモジュールも `#check_model` を実行しなければ、証明は要求されません。[`#saniwa_ir`](../ir.md) も証明を要求しません。

## 1歩と状態

- 1歩は、アクションが起こることです。起こるアクションは `some` を返します。`attacker action` も1歩に含めます。
- どのアクションも実行しない遷移は、1歩に含めません。
- `pick` と `generate` は、集合のすべての要素を対象にします。
- イベントを適用するモデルや読むモデルでは、状態は `World` と `History` の組です。
- すべての命題は、[外部関数](vocabulary.md#外部関数)のすべての実装を対象にします。`Reachable` はすべての歩で同じ実装を使います。

## 補助の不変条件

アクションの命題が仮定するのは、操作の前にすべての不変条件が成り立つことだけです。状態が到達できることは仮定しません。このため到達できるすべての状態で成り立つ不変条件でも、証明できない場合があります。この場合は、操作が前提にしている性質を別の不変条件として宣言します。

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

`borrowersAreMembers` がなければ、本の返却が `lastReadersAreMembers` を保つことを証明できません。会員でない人が本を借りている状態も、`lastReadersAreMembers` を満たします。その状態で本を返すと、会員でない人が記録されます。補助の不変条件は、通常の `invariant` として書きます。モデルの全体は `Tests/Models/Preservation/Auxiliary.lean` にあります。

## 残った命題の証明

命題を型とする定理を書きます。定理は `#check_model` より前に置きます。

```lean
theorem addKeepsGenresCovered : Obligation.everyGenreHasABook.add := by
  intro book genre s s' _ covered _ step
  ...
```

アクションの命題の変数は、次の順に並びます。

1. 外部関数の実装です。`intro` では `_` で受け取ります。
2. アクションが選ぶ値です。
3. 操作の前の状態です。履歴があるモデルでは、操作の前の履歴が続きます。
4. 操作の後の状態です。アクションが履歴を変える場合は、操作の後の履歴が続きます。
5. 不変条件ごとの仮定です。不変条件の名前の順に並びます。
6. 操作が起こるという仮定です。

完全な証明の例は `Tests/Preservation/Catalogue.lean` にあります。

命題が偽の場合もあります。偽であることは、具体的な状態を使って否定を証明すると示せます。

```lean
open Saniwa.Model

theorem uncheckedTerminalBreaks : ¬ Obligation.borrowersAreMembers.borrowUnchecked := by
  intro kept
  have broken := kept ⟨"atlas"⟩ ⟨"eve"⟩ World.initial _ (by decide) rfl
  exact absurd broken (by decide)
```

この証明の状態は、到達できる状態でなくても構いません。到達できる状態が不変条件を破ることは、`Reachable` のコンストラクタで状態を組み立てて示します。例は `Tests/Preservation/Terminal.lean` にあります。

## 空虚に成り立つ場合

一度も起こらないアクションは、すべての不変条件を保ちます。条件の誤りでアクションが起こらなくなると、そのアクションの命題はすべて証明されます。この結果は、正しい証明の結果と区別できません。重要なアクションが起こることは、`#guard` などで具体的な状態に適用して確認してください。

## モデルの条件

- `state` の宣言が必要です。手書きの `World` には初期状態がありません。
- 不変条件とアクションが、それぞれ1つ以上必要です。
- アクションの名前に `initial` は使えません。`rec` のように Lean が `Reachable` に生成する定義の名前も使えません。

`#model_obligations` の後に宣言を追加すると、`#check_model` はエラーを報告します。
