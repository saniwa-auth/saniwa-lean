# 開発

[English](../development.md) | 日本語

この文書では、リポジトリの構成を説明します。ビルド・テスト・CI が検査する内容も分かります。

## ディレクトリ構成

- `Saniwa/`: 言語の実装
  - `Lex.lean`・`Grammar.lean`・`Grammar/`・`Layout.lean`: 構文とインデントの規則
  - `Syntax.lean`・`Load.lean`: コマンドとモデルのファイルの読み込み
  - `Deps.lean`・`Env.lean`・`State.lean`: 宣言の登録と処理順の管理
  - `ToCore.lean`・`ToCore/`・`Core.lean`・`Core/`: 宣言の検査と内部表現
  - `Emit.lean`・`Emit/`・`Events.lean`・`Obligation.lean`: Lean の定義の生成と引数の条件の証明
  - `Prelude.lean`・`Outcome.lean`・`Lemmas.lean`: 生成した定義が使う型と証明用の補題
  - `Preservation.lean`・`Preservation/`: 不変条件の命題と証明、`#check_model`
  - `Ir.lean`: `#saniwa_ir` の出力
  - `SourceCheck.lean`: `#saniwa_model` より前にある構文エラーの検出
  - `Ir/`: `saniwa.ir` 形式の型定義・JSON の読み書き・参照と日付と文字列の値の検査。`#saniwa_model` のための変換も含みます
- `Saniwa.lean`: ライブラリの最上位モジュール
- `Tests.lean`・`Tests/`: テスト。テストが読み込むモデルは `Tests/Models/` にあります
- `docs/`: 文書。日本語版は `docs/ja/` にあります
- `.github/workflows/ci.yml`: CI の定義

## Lean のバージョン

`lean-toolchain` は、Lean のバージョンを 4.37.1 に固定しています。バージョンを変更する場合は、次の箇所も更新します。

- `.github/workflows/ci.yml` の `LEAN_VERSION` と `LEAN_SHA256`
- `Tests.lean` のバージョン検査

## ビルドとテスト

### `lake build`

このコマンドは、既定のターゲット `Saniwa` をビルドします。対象は、`Saniwa.lean` とそこから import するモジュールです。テストは実行しません。警告はエラーとして扱います。

### `lake test`

このコマンドは、`Tests` ライブラリをビルドします。検査はビルド中に実行されます。主な検査内容は次のとおりです。

- 生成した Lean の定義と、`#saniwa_ir` の JSON を解釈した結果が一致すること。対象はテストモデルと用意した入力です
- 生成した Lean の定義と、`#saniwa_model` の JSON を解釈した結果が一致すること。解釈する処理は `docs/ir.md` に従い、言語の実装を使いません
- 誤ったモデルに対して、想定したエラーメッセージが出ること
- 作成元以外ではイベントの値を組み立てられないこと
- `saniwa.ir` 形式の文書を読み書きできること。参照・日付・文字列の値の検査が、想定した問題を報告することも対象です
- 定理が `propext`・`Quot.sound`・`Classical.choice` 以外の公理を使わないこと。対象は、`Tests/Axioms.lean` が直接または間接に import する `Saniwa` と `Tests` のモジュールだけです
- Lean が想定のバージョンであること

`Tests/Models/` のファイルを変更すると、`Tests` は再ビルドされます。

## CI

CI は、pull request と `main` への push で実行します。実行環境は Ubuntu 24.04 です。

1. GitHub のリリースから公式配布の Lean を取得する。
2. 取得したファイルの SHA-256 を検証する。
3. `lean-toolchain` が `LEAN_VERSION` と一致することを検査する。
4. `lake build` を実行する。
5. `lake test` を実行する。
