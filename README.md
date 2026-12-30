# Foundation

Lean 4 で暗号の安全性を証明するライブラリです。ひとつの証明から、帰着プログラム、優位性の上界、実行資源の証拠を取り出せます。

## 最初の証明

二つの仮定から結論を導く例です。`r` が登録済みの二前提規則で、`.hyp 0` と `.hyp 1` がそれぞれ左と右の仮定を選びます。

```lean
module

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

## 確率核を射として合成する

`Stoch.of X` は型 `X` を標本空間とする対象です。`X` から `Y` への確率核をそのまま射に使えます。射の合成 `≫` は、最初の分布から得た値を次の核に渡す `PMF.bind` に計算されるので、等式は `rfl` で証明できます。

```lean
module

import Foundation.Probability

open CategoryTheory Foundation.Probability

variable {X Y Z : Type}

example (p : Kernel X Y) : Stoch.of X ⟶ Stoch.of Y := p

example (p : Stoch.of X ⟶ Stoch.of Y) (q : Stoch.of Y ⟶ Stoch.of Z) (x : X) :
    (p ≫ q) x = (p x).bind q := rfl

example (p : PMF X) (q : PMF Y) (r : PMF Z) (R : X → Y → Prop) (S : Y → Z → Prop)
    (h : RelLift R p q) (k : RelLift S q r) :
    RelLift (Relation.Comp R S) p r :=
  h.comp k
```

最後の例では、分布 `p` と `q` の間に関係 `R` を満たすカップリングがあり、`q` と `r` の間に関係 `S` を満たすカップリングがあると仮定しています。`h.comp k` は共通の中間分布 `q` を介して両端を結びます。

mathlib の `KleisliCat PMF` との圏同値は [`Stoch.kleisliCatEquivalence`](Foundation/Probability/Category.lean) です。
可測空間上の Markov 核を使うときは [`Foundation.Probability.Measurable`](Foundation/Probability/Measurable.lean) を読み込みます。`Stoch.measurable` は離散空間を可測空間として扱う忠実関手です。出力型が可算なら、`Stoch.homEquiv` で二つの圏の射を相互に変換できます。

## 複数のプロトコルを合成する

[`Foundation.UC`](Foundation/UC.lean) では、環境が複数のセッションを交互に呼び出せるモデルで、実プロトコルが理想機能を実現することを証明します。`Realizes.compose` は二つの部品と上位プロトコルの誤差を足し合わせます。[使い方と証明の範囲](docs/uc.md) と [二つの通信路を中継する例](Foundation/Examples/UC.lean) があります。

[セル機械と共有状態の扱い](docs/uc-machines.md) では、有限コードで与えたシミュレータを組み合わせ、一つのストアを読み書きする二つのセッションを扱います。同期的な機械実行との同値性と、一様な実装を持たない方式族の反例も解説します。

## 適応的選択暗号文攻撃に対する安全性を証明する

[`Foundation.CHK`](Foundation/CHK.lean) では、ID ベース暗号と強い一回限り署名を組み合わせた公開鍵暗号を扱います。`CHK.advantage_le` は、IND-CCA2 の優位性を選択的 ID-CPA の優位性と署名の偽造成功確率の和で抑えます。`CHK.secure` は、二つの帰着が許容する攻撃者クラスを保つときの漸近的安全性を導きます。

[一様多項式時間の証明](docs/chk-ppt.md) では、`CHK.PPT.Suite.secure_code` で有限プログラムに対する IND-CCA2 安全性を導きます。`CHK.PPT.proof` は二つの帰着プログラムと優位性の上界を得られる `Crypto.Proof` です。

[使い方と証明の範囲](docs/ind-cca2.md) では、チャレンジ暗号文の復号をゲーム側で制限する方法、優位性 0 と確率核の入力独立性の同値、追加の互換性仮定を使わない IND-CPA への含意を説明しています。[Lean の例](Foundation/Examples/PKE/CHK.lean) もあります。

## Fiat–Shamir 署名の偽造不能性を証明する

[`Foundation.FiatShamir`](Foundation/FiatShamir.lean) は、ヒント付き wHVZK と特殊健全性を使って古典 ROM での EUF-CMA を扱います。`FiatShamir.Sigma.bound` が具体的な成功確率の上界を、`FiatShamir.secure` が攻撃者クラスごとの漸近的安全性を与えます。[前提と使い方](docs/fiat-shamir.md) と [Lean の例](Foundation/Examples/Signature/FiatShamir.lean) があります。

[`Foundation.SQIsign`](Foundation/SQIsign.lean) は v3.0 の圧縮署名のゲームをこの定理に接続します。古典 ROM の帰着プログラム、量子攻撃者に対する条件付き上界とハッシュ問い合わせがない場合の無条件上界については [証明範囲と残る仮定](docs/sqisign.md) を参照してください。

## import を選ぶ

ファイルの先頭に `module` と書き、使う分野を `import` します。証明に必要な論理と確率論は `import Foundation` でそろいます。具体的な機械や暗号方式もまとめて使う場合は `import Foundation.All` を選びます。

| 用途 | import |
|---|---|
| 標準の証明基盤 | `Foundation` |
| 述語論理、文脈の圏、モデル | `Foundation.Logic` |
| 固定長ビット列とリスト変換 | `Foundation.Bits` |
| 確率核、期待値、Markov 圏、完全秘匿性 | `Foundation.Probability` |
| 条件付き分布、カップリング、関係の持ち上げ | `Foundation.Probability.Conditional`、`Foundation.Probability.Coupling`、`Foundation.Probability.Relation` |
| 対話的なプロトコルの統計的 UC 安全性と合成 | `Foundation.UC` |
| 一様なセル機械による攻撃者とシミュレータ | `Foundation.UC.PPT` |
| 共有状態を保持する合成 | `Foundation.UC.Shared` |
| 同期機械とスクリプトの相互変換 | `Foundation.UC.Activation` |
| 離散確率核と可測空間上の Markov 核の対応 | `Foundation.Probability.Measurable` |
| 暗号の規則と導出だけを使う | `Foundation.Crypto.Proof` |
| 配線と合成を含む証明図式を使う | `Foundation.Crypto.Diagram` |
| 安全性の解釈、上界、コード生成、終端規則 | `Foundation.Crypto` |
| [同種写像暗号の検証範囲](docs/isogeny.md) | `Foundation.Isogeny` |
| SQIsign の古典・量子 ROM 安全性と仮定 | `Foundation.SQIsign` |
| 有限レジスタの量子ランダムオラクル | `Foundation.QROM` |
| ヒント付き Fiat–Shamir と古典 ROM の EUF-CMA | `Foundation.FiatShamir` |
| IND-CCA2 の合成定理と具体的な帰着 | `Foundation.CHK` |
| CHK の多項式時間安全性と二前提の証明規則 | `Foundation.CHK.PPT` |
| 公開鍵暗号や署名の安全性定義、DDH の仮定 | `Foundation.Notions`、`Foundation.Assumptions` |
| 実行時間と資源の上界、手続きの合成 | `Foundation.Resources` |
| 証明図式とゲーム比較 | `Foundation.Polygraph`、`Foundation.Games` |
| 帰着規則と実行モデルの接続 | `Foundation.Backends` |
| 具体的な実行モデル | `Foundation.Machine`、`Foundation.Oracle` |
| PRG 暗号の定義だけを使う | `Foundation.Symmetric.PRG.Encryption` |
| PRG 暗号の定義、証明、実装を使う | `Foundation.Symmetric.PRG` |
| 方式ごとの証明 | `Foundation.Symmetric`、`Foundation.Hash`、`Foundation.ElGamal` |
| 使用例を除く全機能 | `Foundation.All` |

方式を一つだけ使うときは、`Foundation.Symmetric` の下にある `PRG`、`PRFCounter`、`OneTimePad`、`RandomFunctionMAC`、`SecretPrefixMAC`、`EncryptThenMAC` のいずれかを選べます。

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

2回目からは `python3 scripts/verify.py --quick` で、依存関係と入門例、このページのコードを確認できます。

| コマンド | 対象 |
|---|---|
| `lake build` | 標準入口 `Foundation` |
| `lake test` | 全機能と使用例のビルド、各例の `#guard` などの検査 |
| `lake lint` | 標準入口とその依存先の lint |
| `lake --wfail lint Foundation.All Foundation.Examples` | 全機能と使用例の lint |

CI はビルド時の警告もエラーとして扱います。[開発ガイド](docs/architecture.md) は新しいモジュールの書き方を、[検証ガイド](docs/verification.md) は公理依存の監査まで含む手順を説明します。

## ドキュメント

- [独立な成分の自動発見](docs/research-discovery.md) では、有限体系の分割探索と四つの評価値の最適化を実装し、最大分割が一意でない例を示します。
- [相互作用する証明変換の分解](docs/research-interaction.md) では、仮定と最大幅を保って比較を分解・再合成できる三条件を証明し、同期操作を例に限界を示します。
- [仮定数と局所幅のパレート境界](docs/research-guard-pareto.md) では、独立な仮定と共有する仮定について最適な比較証拠を構成し、実現できる境界を特徴付けます。
- [仮定保存と局所性のトレードオフ](docs/research-guard-width.md) では、仮定を一つ許すと比較に必要な最小幅が任意の大きさから2に縮む例を示します。
- [局所図式の限界と比較証拠の自動生成](docs/research-generation.md) では、境界長の反例、無限の規則集合での有限経路の比較、機械実行の時間保証を扱います。
- [混合回路の比較生成と鍵生成を含む実行保証](docs/research-completion.md) では、18構造規則の正規化、ゲーム経路の判定、MACの計上時間を扱います。
- [局所的な整合性証明から得られる保証](docs/research-coherence.md) では、ゲームの確率差と変換誤差、配線の比較証拠にかかる費用を扱います。
- [暗号の証明を圏論で読む](docs/categorical-logic.md) では、述語の量化、帰着、確率核、ゲーム比較を、対応する Lean の定理と例からたどれます。
- [安全性論理と実行資源](docs/crypto-logic.md) と [ポリグラフによる推論と証明変形](docs/polygraphic-security.md) は、導出からのプログラム生成と保存する保証を説明します。
- [前提数0の推論](docs/issue11.md) で、完全秘匿性と PRG 暗号の仮定の使い方を比較できます。
- [ROM への接続経路](docs/rom-shortest-path.md)、[理想サービス](docs/issue12.md)、[秘密接頭辞 MAC の帰着](docs/issue13.md) では、機械での実行と安全性の関係をたどれます。
- [対話コードの符号化](docs/issue14-structured-code.md) と [棄却サンプリングの有限打切り](docs/issue15-bounded-rejection.md) は、それぞれ保存量と停止保証を扱います。
