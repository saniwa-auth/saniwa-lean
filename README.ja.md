# saniwa-lean

[English](README.md) | 日本語

このプロジェクトの目的は、標準仕様への準拠と実装の自由度を両立した OpenID Provider を構築できるようにすることです。

この目的のために、saniwa-lean は [Lean 4](https://lean-lang.org/) を基盤とする仕様記述言語を提供します。利用者はシステムの振る舞いをモデルとして記述し、その根拠となる要件も記録します。saniwa-lean がモデルから Lean の定義を生成するので、モデルの性質は Lean で証明できます。

## 現在の対応範囲

この言語は開発中であり、構文が変わる可能性があります。OpenID Connect と OAuth の規則は、まだリポジトリにありません。現在あるモデルは、本を貸し出す図書館などの小さなテスト用の例だけです。

利用できる機能は次のとおりです。

- 型・定数・外部関数・状態・規則・状態遷移・アクション・イベント・不変条件・主張の宣言
- 出典の文書・要件・設計判断の宣言と、規則との紐付け
- モデルからの Lean の定義の生成
- 各主張に証明があるかどうかの確認
- 到達できるすべての状態で不変条件が成り立つことの証明
- `#saniwa_model` による、モデルの[中間表現](docs/ir.md)の JSON 出力

次のものは利用できません。

- **動作する OpenID Provider と、そのコード生成**
- OpenID Connect と OAuth の標準仕様に基づく規則と、これらのプロトコルに関する証明

すべての制限は[制限事項](docs/ja/limitations.md)を参照してください。

## しくみ

```mermaid
flowchart LR
  model["モデル<br>規則・アクション・主張"]
  defs["Lean の定義"]
  proofs["Lean で書いた証明"]
  check["#check_claims<br>未証明の主張を報告"]
  model -->|生成| defs
  defs --> proofs --> check
```

## ビルドとテスト

`lean-toolchain` に記載されたバージョンの Lean をインストールしてから、次のコマンドを実行します。

```sh
lake build
lake test
```

## ドキュメント

- [仕様記述言語](docs/ja/language.md): 宣言の種類とモデルの検査
- [語彙の宣言](docs/ja/vocabulary.md): 型・固定値・外部関数・状態の宣言
- [不変条件](docs/ja/invariants.md): 不変条件の証明と、証明の対象
- [規則の根拠](docs/ja/bases.md): 根拠を書く場所と、`require` が条件を受理する基準
- [中間表現](docs/ir.md): モデルを表す JSON 形式。策定中で、文書は英語です
- [制限事項](docs/ja/limitations.md): 言語と検査が対応していない範囲
- [開発](docs/ja/development.md): リポジトリの構成・テスト・CI

## ライセンス

saniwa-lean は [MIT License](LICENSE) で公開しています。
