# 証明基盤の構成

[最初の証明](../Foundation/Examples/Start.lean) を読むときは、まず `Crypto.Proof` と `Crypto.Diagram` に注目してください。どちらも同じ規則と仮定から結論を導きます。証明を書く段階で、特定の暗号方式や計算機を選ぶ必要はありません。

## 証明から何を取り出すか

| 入力 | 操作 | 結果 |
|---|---|---|
| 文脈 `Γ`、目標 `X`、公開パラメータ `F` | [`Proof Γ X F`](../Foundation/Crypto/Proof.lean) | 各前提の型と位置を検査した導出 |
| 証明 `p` | [`p.arrow`](../Foundation/Crypto/Compile.lean) | 文脈の圏で合成できる一出力の射 `Arrow Γ X F` |
| 証明 `p` と結論側のコード `c` | [`p.run c`](../Foundation/Crypto/Proof.lean) | 仮定の位置と、各位置に渡すコードの順序付きリスト |
| 証明 `p` | [`Diagram.ofProof p`](../Foundation/Crypto/Diagram.lean) | 配線と合成を明示した図式 |
| モデル `M` と証明 `p` | [`M.sound p`](../Foundation/Crypto/Model.lean) | 仮定の安全性から結論の安全性を導く定理 |
| 同じ `M` と `p` | [`M.loss p`、`M.bounded p`](../Foundation/Crypto/Bounds.lean) | 仮定の上界を結論の上界に変換する式と、その正当性 |
| さらに攻撃者 `A` と実行証拠 `W` | [`M.runWitnesses p A W`](../Foundation/Crypto/Bounds.lean) | 各出力のコードと実行証拠 |

`.hyp 0` を二度使うと、`run` は位置が同じ出力を二つ返します。仮定を共有しても使用回数は残ります。たとえば `p : Proof (Context.copies 2 A) X F` に対して、`p.contract` は前提を `Context.one A` にまとめます。[`Proof.contract_arrow`](../Foundation/Crypto/Proof.lean) はこれが対角射との合成になることを示し、`Proof.run_contract` は生成されるリストの仮定番号だけが 0 に変わることを示します。

`Diagram.toProof_ofProof` は証明から作った図式を読み戻すと元の証明になることを示します。図式の配線が違っていても同じ射になる場合があるので、逆向きには [`Diagram.cell_eq_arrow`](../Foundation/Crypto/Diagram.lean) で射を比較できます。

## 依存の向き

矢印は、左のモジュールが右のモジュールを import する向きです。下図では `Foundation.Crypto.` を省き、主要な経路だけを示します。

```text
Diagram ──→ Compile ──→ Proof ──→ Language ──→ Code
                │          └───→ Plan ──────→ Code
                └─────→ PlanCategory ──→ Plan

Diagram.Model ──→ Diagram
      └─────────→ Category ──→ Translation ──→ Bounds ──→ Quote ──→ Model
                  └─────────→ Compile                              ├──→ Proof
                                                                   └──→ Logic.General.Tree ──→ Signature
```

- [`Foundation.Logic`](../Foundation/Logic.lean) は述語、規則、文脈、カットとモデルを定義します。[`Foundation.Probability`](../Foundation/Probability.lean) はこの層の述語を使い、確率核、期待値、完全秘匿性を扱います。
- [`Foundation.Bits`](../Foundation/Bits.lean) は固定長ビット列、リスト表現、両者の演算の一致を扱います。[一様分布に関する定理](../Foundation/Probability/Bits.lean) は確率の層に置きます。計算機、オラクル、方式ごとの証明は同じビット列の演算を使います。
- [`CodeSystem`](../Foundation/Crypto/Code.lean) はコードの型と基本コンパイラを与え、[`Language`](../Foundation/Crypto/Language.lean) は規則とコンパイラを対応させます。`Proof` と `Diagram` からのコード生成は、この情報だけで決まります。
- [`Signature`](../Foundation/Crypto/Signature.lean) は各目標に安全性の意味を与えます。各規則には証明付きの帰着を登録し、そのコンパイラが `Language` の指定と一致することを示します。`Model` は公開パラメータを実際のインスタンス族に写し、規則に沿った引き戻しと可換になることを保証します。
- [`Foundation.Notions`](../Foundation/Notions.lean) と [`Foundation.Assumptions`](../Foundation/Assumptions.lean) には、安全性の定義と仮定があります。[`Foundation.Resources`](../Foundation/Resources.lean) では、特定の機械を選ぶ前に実行時間や手続きの合成を扱えます。
- [`Foundation.Backends`](../Foundation/Backends.lean) が帰着規則と実行モデルを結びます。[`Foundation.Machine`](../Foundation/Machine.lean) と [`Foundation.Oracle`](../Foundation/Oracle.lean) は具体的な実行を扱います。方式の証明は [`Foundation.CHK`](../Foundation/CHK)、[`Foundation.Hash`](../Foundation/Hash)、[`Foundation.Symmetric`](../Foundation/Symmetric)、[`Foundation.ElGamal`](../Foundation/ElGamal) に置きます。たとえば [PRG の実行との接続](../Foundation/Symmetric/PRG/Backend.lean) は [共通の実行モデル](../Foundation/Crypto/Logic/General/Backends.lean) を利用します。

### 必要な定義だけを読む

[Fiat–Shamir 署名の証明](fiat-shamir.md) は `Foundation.FiatShamir` に置きます。`Sigma` が対話記録の分布、`Game` が署名・検証と共有オラクルを定めます。`Reduction` と `Soundness` で有限の評価を証明し、`Security` で攻撃者クラスに対する安全性へ持ち上げます。

[同種写像暗号](isogeny.md) の入口は `Foundation.Isogeny` です。CSIDH の曲線および類群の層を CSI-FiSh と鍵カプセル化が利用します。`Isogeny.Hashed` では量子ハッシュの比較定理と各方式の秘密鍵分布を分離しています。

[SQIsign v3.0](sqisign.md) の圧縮署名は `Foundation.SQIsign.Game` で一般ゲームに接続します。`Foundation.SQIsign.PPT` は CHK と共通の命令列を使います。`Foundation.SQIsign.Reduction` 配下で帰着プログラムの生成と実行証明を分離しています。量子オラクル、部分測定、測定後の再設定は `Foundation.QROM` に置き、`Foundation.SQIsign.QuantumSecurity` で署名方式の検証条件と結び付けます。

[IND-CCA2 の証明](ind-cca2.md) では、`Foundation.Probability.Query` が適応的な要求と乱択を表し、`Foundation.Notions` がゲームの規則を定めます。`Foundation.CHK` が方式を構成し、二つの帰着と安全性を証明します。[`Foundation.CHK.PPT`](chk-ppt.md) が有限プログラムの実行時間を証明し、二つの帰着を `Crypto.Proof` の規則として解釈します。既存のオラクルプログラムからの変換は [`Foundation.Oracle.Query.Stateless`](../Foundation/Oracle/Query/Stateless.lean) に置いています。

[PRG 暗号の定義](../Foundation/Symmetric/PRG/Encryption.lean) は `import Foundation.Symmetric.PRG.Encryption` で読めます。[方式全体](../Foundation/Symmetric/PRG.lean) を使う場合は `import Foundation.Symmetric.PRG` と書きます。実行モデルにも `Foundation.Machine.Binary`、`Foundation.Machine.Native`、`Foundation.Oracle.OneUse` などの入口があります。

[プロトコルの合成](uc.md) は `import Foundation.UC` で使えます。`Foundation.UC.Security` が有限の誤差を扱い、`Foundation.UC.Family` が無視可能性へ持ち上げます。`Foundation.UC.Category` は統計的実現を射として扱います。実行モデルを制限する場合の閉性条件は `Foundation.UC.Restricted` に分離しています。

[`Foundation.UC.PPT`](uc-machines.md) は `Foundation.CHK.PPT.Time` が公開するセル機械と時間の証明を再利用し、方式固有の帰着には依存しません。`Foundation.UC.Shared` はストア更新を保つ合成、`Foundation.UC.Activation` は命令ごとの実行を担当します。三つの関係を示す定理は `Foundation.UC.Integration` にあります。

依存先を決めるときは、定理の仮定に必要な層を確認します。たとえば確率差の三角不等式 `probabilityGap.triangle` は [離散確率](../Foundation/Probability/Discrete.lean) にあります。この定理だけを使うファイルは機械の実行モデルを読み込む必要がありません。

次のコマンドで、指定したモジュールとそこから読み込むプロジェクト内の全ファイルを `local_sources` に出力できます。

```sh
python3 scripts/check_public_imports.py --sources-for Foundation.Symmetric.PRG.Encryption
```

## 証明を追加する

1. 規則を組み合わせるには `open Crypto` で `Context.one`、`Context.two`、`Context.copies` のいずれかを選び、返り値を `Proof Γ X F` と書きます。`.hyp i` が仮定の番号と判断を確認します。`.step` は単項規則一つ、`.unary` は単項規則の列、`.binary` は二つの前提を使います。前提がゼロの規則を含む場合は [`Terminal.Rules`](../Foundation/Crypto/Terminal/Rules.lean) を使えます。
2. 公開パラメータが固定なら `Params.unit` と `Model.unit` を使います。基本規則の可換性を示せば、単項規則の合成に対する証明はライブラリが補います。パラメータの式を残す場合は `Params.symbolic` と `Model.symbolic`、インスタンス族を直接使う場合は [`Params.ofSignature` と `Model.ofSignature`](../Foundation/Crypto/Quote.lean) が対応します。
3. 二つの仮定があるときは `M.sound₂ p left right` と `M.bounded₂ p ε left right` にそれぞれの証明を渡せます。[二前提の例](../Foundation/Examples/MultiAssumption.lean) と [異なるモデルで同じ証明を解釈する例](../Foundation/Examples/ProofModels.lean) も参照してください。

## モジュールを追加する

再利用する定理はその概念を定義する層に置き、用途別の入口から `public import` します。たとえば共通鍵方式の定理は [`Foundation.Symmetric`](../Foundation/Symmetric.lean) から [`Foundation.All`](../Foundation/All.lean) に届くようにします。使用例や失敗例は [`Foundation.Examples`](../Foundation/Examples.lean) から到達できるようにします。ライブラリは使用例に依存しません。

依存関係の検査では、`Foundation.Crypto.Semantics` から機械やオラクルへの依存、機械からオラクルへの依存、ハッシュから共通鍵方式への依存を禁止しています。たとえばハッシュ関数を使う MAC の接続定理は共通鍵方式の側に置きます。

### Lean の書き方

- ファイルの先頭に `module` と書きます。[Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) の `requiresModuleSystem` を有効にしているため、`module` のないファイルからこのライブラリを読み込むと警告が出ます。利用者にも必要な依存先には `public import`、このファイルの証明にだけ使う依存先には `import` を使います。同じ種類の import は名前順に並べます。[Lean のモジュールと公開範囲](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/) に詳しい説明があります。
- 公開する定義の本体を利用側の計算や `rfl` でも使うときは `@[expose] public section` を使います。ファイル内だけで使う補題は `private theorem` にします。[標準入口](../Foundation.lean) と [証明の定義](../Foundation/Crypto/Proof.lean) が例です。
- [mathlib の命名規則](https://mathlib.org/contribute/naming.html) に合わせ、型は `CodeSystem`、値や関数は `runWitnesses`、定理は `run_contract` のように書きます。仮定の番号は 0 から始め、文脈 `Γ` から推論できる引数は省略します。
- [mathlib の文書規約](https://mathlib.org/contribute/doc.html) を参考に、import の後に `/-!` で始まる見出しと概要を置きます。公開定義の直前に `/-- … -/` で意味や使い方を書くと、エディタで名前にカーソルを合わせたときに読めます。本文は [スタイルガイド](https://mathlib.org/contribute/style.html) に沿って原則 1 行 100 文字までに収めます。

機械の命令のように、引数を持たない帰納型に `Encodable` を付ける場合は [`Machine.Basic`](../Foundation/Machine/Basic.lean) の例を参照してください。[mathlib 4.33 の導出処理](https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/Tactic/DeriveEncodable.lean) は非公開の木を経由します。型を定義するファイルで `import all Mathlib.Tactic.DeriveEncodable` と `open scoped Machine.Encoding` を指定し、型の定義後に `derive_encodable 型名` と書きます。補助定義はファイル内に留め、公開するインスタンスは `opaque` にしています。利用側では通常の import で符号化と復号を実行でき、往復の証明には `Encodable.encodek` を使えます。[命令を復号するテスト](../Foundation/Examples/BitMachine.lean) もあります。

[依存関係の検査](../scripts/check_public_imports.py) は Lean のパーサで各 import を読みます。実装を追加したら、次の順で確認できます。

```sh
python3 scripts/check_public_imports.py
lake build Foundation.Examples.Start
lake --wfail test
lake --wfail lint Foundation.All Foundation.Examples
```

標準入口を使う例、README のコード、公理依存をまとめて確認する方法は [検証ガイド](verification.md) にあります。
