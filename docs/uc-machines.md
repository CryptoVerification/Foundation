# 一様なセル機械と共有状態を使う UC 証明

二つのプロトコルが同じ状態を更新するときは、`Shared.link` でつなぎます。
セッションごとに選んだシミュレータが一様なプログラムなら、
[`UC.Activation.joint`](../Foundation/UC/Integration.lean) で両方を操作する攻撃者に対して
同期的な機械実行の安全性を導けます。

## 共有するストアを指定する

`Shared G H A` は正規の窓口 `H`、ネットワーク側の窓口 `A`、共有状態の型 `G` を持ちます。
`R.link U` はセッションの私有状態だけを別々に確保します。
`(R.link U).close μ` がストアの初期値を分布 `μ` から一度だけ引きます。

```lean
module

import Foundation.UC.Shared

open UC

example {G : Type} {H K A B C D : Port}
    {R : Shared G H A} {F : Shared G H B} {U : Shared G K C} {V : Shared G K D}
    {a : Converter B A} {b : Converter D C}
    (h : R.Implements F a) (k : U.Implements V b) (μ : PMF G) :
    Realizes ((R.link U).close μ) ((F.link V).close μ) 0 :=
  h.compose k μ
```

[`Shared.Implements`](../Foundation/UC/Shared/System.lean) の局所証明では、実装の私有状態を
理想側の私有状態とシミュレータの記憶に写します。初期分布の一致に加え、両方の窓口で
**任意のストア値から始めて、応答・次の私有状態・次のストアの同時分布が一致すること**が必要です。
途中のストア更新は相手の次の呼び出しにも見えます。シミュレータがストアを直接操作することはできません。

- `h.link k` で再び局所証明が得られます。さらに別のセッションを接続できます。
- `h.frame U μ` は、同じストアにアクセスする任意の `U` をそのまま残します。
- 近似的な実現には [`Realizes.joint`](../Foundation/UC/Shared.lean) を使えます。
  共有実装全体がタグ付きの独立な `k` セッションを誤差 `ε` で実現する証明を渡します。
  個々のセッションの誤差を `δ`、上位の誤差を `η` とすると上限は `ε + k × δ + η` です。
  セッションを一つずつ観測した証明だけでは相関を制御できません。
  この分け方は [Canetti と Rabin の共同状態の合成](https://www.iacr.org/cryptodb/archive/2003/CRYPTO/1067/1067.pdf#page=9) を参考にしています。

[レジスタの例](../Foundation/Examples/UCIntegration.lean) では同じ観測者が第一セッションで書き込み、
第二セッションで読み取ります。`shared_read` は真、`private_read` は偽を確率 1 で返します。

## 計算を有限コードに限定する

[`PPT.policy`](../Foundation/UC/PPT/Policy.lean) は `RealizesIn` の具体的な実行モデルです。
`PPT.Secure R F` は、許された任意の攻撃者ネットワークに対して一つの許されたシミュレータを固定し、
その後に選ばれる各テストネットワークの識別誤差が無視可能であることを要求します。

| 型 | 実行するもの |
|---|---|
| `PPT.Agent` | 固定のセル命令列、転送線、逐次接続、並列接続 |
| `PPT.Local` | 二つの入口で私有状態を共有する機械とその接続 |
| `PPT.Test` | セル命令列で指定した環境と、合成証明が生成する環境 |

[`CHK.PPT.Code`](../Foundation/CHK/PPT/Machine.lean) の命令列は全パラメータで同一です。
`PPT.Shape` はセル、読み取り、ビット入出力、これらのタグ付き和に対応します。
生のプログラムに任意の Lean 関数を渡す入口はありません。特殊な型を直接観測したい場合は
対応する形状と符号化が必要です。任意の型に対する転送線はメッセージを解釈しません。

[`PPT.execute_eq`](../Foundation/UC/PPT/Execution.lean) は、状態を持つ乱択応答器に対する
セル実行と型付きスクリプトの出力・最終状態が一致することを示します。
[`PPT.experiment`](../Foundation/UC/PPT/Bounds.lean) では、局所システムと攻撃者、環境の
三者が許されたネットワークなら、実験全体の出力に多項式で有界なサンプリング証明が得られます。
環境の上限が `t`、攻撃者を含む応答器の初期化・各呼び出しの上限が `u` の場合、
証明で使う上限は `u + t × (u + 1)` です。

命令の手数はセルを参照で共有する[計算モデル](chk-ppt.md)に従います。
`Samples` は分布を生成する乱択の証明です。任意の Lean 関数の CPU 時間や
テープへの直列化時間は保証しません。`Secure` 自体は実世界や理想機能の実行可能性を課さないため、
実験全体の上限が必要なときは `Local` も与えます。

## 機械実行との同値性の範囲

[`Activation.Machine`](../Foundation/UC/Activation/Machine.lean) は命令ごとに停止、局所乱択、
要求送信のいずれかを選びます。要求した側は応答まで停止し、受信側の状態は次の呼び出しまで残ります。
`drive` はスクリプトを経由せず直接実行します。

| 定理 | 証明した内容 |
|---|---|
| `Activation.exec_eq` | 機械の直接実行とスクリプトの勝敗分布が一致する |
| `Activation.emulates_iff` | 同期的で整礎な機械の模倣と `Realizes` が同値になる |
| `Activation.emulatesIn_iff` | 変換後のプログラムに同じ許容条件を課すと `RealizesIn` と同値になる |
| `PPT.Secure.joint`、`Activation.joint` | 共有ストアの局所証明と一様なシミュレータから両意味論の安全性を導く |

[Canetti の UC](https://par.nsf.gov/servlets/purl/10256860) は、動的な機械インスタンスの生成、
識別子を伴う通信、機械の計算資源の制約を含みます。本実装の構成状態は抽象型で、呼び出しは同期的です。
原論文の任意の対話型チューリング機械との双方向シミュレーションや、多項式時間の保存は未証明です。

全方式族を対象に一様な有限コードへの変換を要求すると反例があります。
[`no_uniform_translation`](../Foundation/UC/Activation/Separation.lean) は、各コードを無限に多くの
パラメータに割り当て、そのコードから受理確率が少なくとも 1/2 離れるビットを選びます。
[`statistical_not_uniform`](../Foundation/UC/Activation/Uniform.lean) は、この分布をネットワーク側から
観測できる例に変換します。各パラメータで誤差ゼロの実現があっても、指定された可算なコード体系では
どの一様シミュレータにも無視できない誤差が残ります。反例の実世界自体が一様に実装できるとは限らないため、
効率的な方式同士に限定した同値性はこの反例の対象外です。
