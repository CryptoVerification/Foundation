# プロトコルを合成して安全性を証明する

`import Foundation.UC` で、状態を持つプロトコルの統計的 UC 安全性を扱えます。
中心となる [`Realizes.compose`](../Foundation/UC/Security.lean) は、二つの部品を理想機能に置き換えて上位プロトコルの証明を再利用します。

たとえば、通信路を二つ使うプロトコルを考えます。各通信路の実装誤差を
`ε`、`δ`、理想通信路を使った上位プロトコルの誤差を `η` とすると、
実装を使った全体の誤差は `ε + δ + η` 以下です。二つの通信路を一人の攻撃者が
まとめて観測し、片方の応答に応じて次の呼び出し先を変える場合も含みます。

```lean
module

import Foundation.UC

open UC
open scoped ENNReal

example {H K A B C D E L : Port}
    {R : World H A} {F : World H B} {U : World K C} {V : World K D}
    {G : World E L} {ε δ η : ℝ≥0∞}
    (h : Realizes R F ε) (g : Realizes U V δ)
    (p : Converter (H ⊞ K) E)
    (outer : Realizes ((F.par V).wrap p) G η) :
    Realizes ((R.par U).wrap p) G (ε + δ + η) :=
  h.compose g p outer
```

## シミュレータに何を要求するか

[`World H A`](../Foundation/UC/World.lean) は、正規の利用者の窓口 `H` とネットワーク側の窓口 `A` を持ちます。
両方が同じ非公開状態を更新できます。各要求には応答の型が決まっています。
[`Converter A P`](../Foundation/UC/Converter.lean) は、窓口 `A` に複数回問い合わせて
外部に `P` を提供します。状態を次の呼び出しまで保持でき、正規の窓口にはアクセスできません。

`Realizes R F ε` の量化順序は次のとおりです。

1. ネットワーク側の外部インターフェース `P` と実世界の攻撃者 `a` を任意に選ぶ。
2. 理想機能 `F` に接続するシミュレータ `s` を一つ選ぶ。
3. **すべての環境** `Z` について、`R.plug a` と `F.plug s` で `Z` が真を返す確率の差の絶対値を `ε` 以下に抑える。

環境は正規の窓口と攻撃者の窓口の両方を使い、応答と私的な乱数に基づいて次の要求を選べます。
`Realizes.dummy` により、単純に転送する攻撃者に対するシミュレータを一つ構成すれば十分です。
`Simulates.against` がそのシミュレータに任意の攻撃者を接続します。

## どの証明を使うか

| 操作 | 定理 | 誤差の上限 |
|---|---|---|
| 実現関係を二段つなぐ | `Realizes.trans` | `ε + δ` |
| 独立な二つの状態を持つセッションを組み合わせる | `Realizes.par` | `ε + δ` |
| 上位プロトコルの中で部品を置き換える | `Realizes.wrap` | `ε` |
| 同じ実装を独立に初期化して使う | `Realizes.copies` | `k × ε` |
| 多項式個のセッションを使う | `Statistical.copies` | 無視可能 |

[`Simulates`](../Foundation/UC/Security.lean) 系の定理ではシミュレータの実体も残ります。
たとえば `s` と `t` を並列に組み合わせた後に攻撃者 `a` を接続すると、
全体のシミュレータは `(s.par t).seq a` です。
[`World.exec_par_plug`](../Foundation/UC/Parallel.lean) が、接続順を変えたときの観測分布の一致を証明します。

方式族については、[`Statistical R F`](../Foundation/UC/Family.lean) が
全攻撃者・全環境に共通の無視可能な誤差関数を要求します。
[`Resource H`](../Foundation/UC/Category.lean) はこの実現関係を射とする薄い圏です。
`Resource.parallel`、`Resource.wrap`、`Resource.sessions` がそれぞれの操作を関手として与えます。

## 具体例を読む

[通信路の証明](../Foundation/UC/Channel.lean) は、送信ごとに新しい一様な共有パッドを使い、
平文を確実に届ける受動的な通信路を扱います。ネットワーク側は直近の未読暗号文を一度だけ取り出せます。
次の送信が来ると未読分は上書きされます。理想機能がネットワーク側に返す情報は未読の有無です。

実世界は送信時に暗号文を保存し、シミュレータは観測された時点で一様な文字列を生成します。
`Channel.fill` はこの時間差を埋める確率核です。
[`Simulates.of_kernel`](../Foundation/UC/Simulation.lean) に、初期分布の一致と
各窓口での応答・次状態の同時分布の一致を渡して、誤差ゼロの実現を導きます。

[合成例](../Foundation/Examples/UC.lean) では、最初の通信路の出力を変換して二つ目の通信路に送ります。
`relay_secure` は幅の異なる通信路にも適用できます。`separated` は正規の出力が常に真の世界と常に偽の世界を
どのシミュレータも誤差 1 未満で一致させられないことを示します。

## 適用範囲

- 一回の呼び出しは応答まで進みます。環境は呼び出しの境界で実行順を選びます。
  対話は整礎な木で表現し、無限実行や呼び出し途中の割り込みは扱いません。
- `par` は独立に初期化した非公開状態を使います。鍵や大域的な台帳を共有する場合は、
  [`Shared.link`](uc-machines.md) でストアを一つに保ち、各呼び出しが応答と更新を同時に保つことを証明します。
- [`RealizesIn`](../Foundation/UC/Restricted.lean) では攻撃者、シミュレータ、環境の各族を制限できます。
  `Policy` は転送、合成、環境内での局所実行などに関する閉性を要求します。
  [`PPT.policy`](uc-machines.md) は有限なセル機械のネットワークでこれらの条件を満たします。
  同期的に終了する対話について機械実行との同値性を証明しました。Canetti の一般の対話型チューリング機械との同値性は未証明です。
  既存の IND-CCA2 定理を使う場合にも、目的の理想機能とシミュレータの証明が必要です。

設計にあたり、環境と攻撃者の役割は [Canetti の解説](https://people.csail.mit.edu/canetti/materials/ICALP08.pdf)、
合成と圏論の関係は [Broadbent と Karvonen の論文](https://arxiv.org/abs/2208.13232) を参照しました。
