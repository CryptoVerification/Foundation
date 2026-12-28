# Foundation

Lean 4 で暗号の安全性を証明するライブラリです。ひとつの証明から、帰着プログラム、優位性の上界、実行資源の証拠を取り出せます。

## 最初の証明

二つの仮定から結論を導く例です。`r` が登録済みの二前提規則で、`.hyp 0` と `.hyp 1` がそれぞれ左と右の仮定を選びます。

```lean
import Foundation
open Crypto

variable {K : CodeSystem} {L : Language K} {X Y Z : L.Object}

abbrev inputs (L : Language K) (Y Z : L.Object) : Context (.unit L) :=
  .two ⟨Y, ()⟩ ⟨Z, ()⟩

def combine (r : L.Binary X Y Z) : Proof (inputs L Y Z) X () :=
  .binary r (.hyp 0) (.hyp 1)

example (r : L.Binary X Y Z) (p : K.Code (L.machine X)) :
    ((combine (L := L) r).run p).map Prod.fst = [0, 1] := rfl
```

`Proof Γ X F` は、仮定の文脈 `Γ` から公開パラメータ `F` のもとで目標 `X` を導く証明です。上の例では公開パラメータが固定なので `()` を使います。最後の等式は、生成されたプログラムが左、右の順に仮定を使うことを確かめています。

| したいこと | 書き方 |
|---|---|
| 登録した単項規則を使う | `.step rule child` |
| 単項規則の列を使う | `.unary route child` |
| 同じ仮定を二度使う | `.binary rule (.hyp 0) (.hyp 0)` |
| 同じ仮定の複数の位置を一つにまとめる | `proof.contract` |
| 証明と図式を相互に変換する | `Diagram.ofProof proof` と `diagram.toProof` |
| 文脈の射を得る | `proof.arrow` と `diagram.cell` |
| プログラムを生成する | `proof.run code` |
| 二つの前提から安全性を導く | `model.sound₂ proof left right` |
| 上界と実行証拠を取得する | `model.loss proof` と `model.runWitnesses proof A W` |

[最初の例の全文](Foundation/Examples/Start.lean) では、図式からの復元、仮定の順序と重複、誤った番号の拒否、安全性の導出を確かめます。具体的な機械を使う場合は [単項帰着](Foundation/Examples/CryptoLogic.lean) と [二前提帰着](Foundation/Examples/MultiAssumption.lean) を参照してください。

## 生成されるコードを見る

[実行できる例](Foundation/Examples/Trace.lean) では、各規則が通過したラベルをリストに追記します。最初に左右の枝に `1` と `2` を付け、左の枝だけに `3` を追加します。出力の組の左が仮定の番号、右が生成されたプログラムです。

| 操作 | 出力 |
|---|---|
| 二つの位置にある仮定を使う | `[(0, [1, 3]), (1, [2])]` |
| `proof.contract` で一つの位置にまとめる | `[(0, [1, 3]), (0, [2])]` |

同じ仮定を共有してもプログラムは二つ残ります。型付きのコード生成を試す例なので、安全性の仮定は不要です。

## import を選ぶ

以前の `import Foundation` で具体的な機械や暗号方式も使っていた場合は、下の表から対応する入口を追加してください。まとめて使う場合は `import Foundation.All` で読み込めます。

| 用途 | import |
|---|---|
| 標準の証明基盤 | `Foundation` |
| 述語論理、文脈の圏、モデル | `Foundation.Logic` |
| 固定長ビット列とリスト変換 | `Foundation.Bits` |
| 確率核、期待値、Markov 圏、完全秘匿性 | `Foundation.Probability` |
| 暗号の規則と導出だけを使う | `Foundation.Crypto.Proof` |
| 配線と合成を含む証明図式を使う | `Foundation.Crypto.Diagram` |
| 安全性の解釈、上界、コード生成、終端規則 | `Foundation.Crypto` |
| 公開鍵暗号や署名の安全性定義、DDH の仮定 | `Foundation.Notions`、`Foundation.Assumptions` |
| 実行時間と資源の上界、手続きの合成 | `Foundation.Resources` |
| 証明図式とゲーム比較 | `Foundation.Polygraph`、`Foundation.Games` |
| 帰着規則と実行モデルの接続 | `Foundation.Backends` |
| 具体的な実行モデル | `Foundation.Machine`、`Foundation.Oracle` |
| 方式ごとの証明 | `Foundation.Symmetric`、`Foundation.Hash`、`Foundation.ElGamal` |
| 使用例を除く全機能 | `Foundation.All` |

[構成と依存関係](docs/architecture.md) に、各層の役割と新しい証明を追加する場所をまとめています。

## 自分のプロジェクトで使う

[Lean の版](lean-toolchain) を合わせ、利用側の `lakefile.toml` に次を加えます。

```toml
[[require]]
name = "Foundation"
git = "https://github.com/CryptoVerification/Foundation.git"
rev = "main"
```

`lake update Foundation` の後に `lake build` を実行します。依存先を固定するには、生成した `lake-manifest.json` をプロジェクトと一緒に保存します。

## このリポジトリで試す

```sh
nix develop --no-update-lock-file .#default
python3 scripts/verify.py --quick --fetch-cache
lake env lean Foundation/Examples/Trace.lean
```

2回目からは `python3 scripts/verify.py --quick` で、依存関係と入門例、README のコードを確認できます。`lake build` は標準入口をビルドします。全機能と使用例は `lake --wfail build Foundation.All Foundation.Examples` で検査できます。CI と同じく、警告があれば失敗します。公理依存の監査を含む手順は [検証ガイド](docs/verification.md) を参照してください。

## ドキュメント

- [暗号の証明を圏論で読む](docs/categorical-logic.md) では、述語の量化、帰着、確率核、ゲーム比較を、対応する Lean の定理と例からたどれます。
- [安全性論理と実行資源](docs/crypto-logic.md) と [ポリグラフによる推論と証明変形](docs/polygraphic-security.md) は、導出からのプログラム生成と保存する保証を説明します。
- [前提数0の推論](docs/issue11.md) で、完全秘匿性と PRG 暗号の仮定の使い方を比較できます。
- [ROM への接続経路](docs/rom-shortest-path.md)、[理想サービス](docs/issue12.md)、[秘密接頭辞 MAC の帰着](docs/issue13.md) では、機械での実行と安全性の関係をたどれます。
- [対話コードの符号化](docs/issue14-structured-code.md) と [棄却サンプリングの有限打切り](docs/issue15-bounded-rejection.md) は、それぞれ保存量と停止保証を扱います。
