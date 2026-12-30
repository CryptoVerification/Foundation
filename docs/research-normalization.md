# 二つの並列配線を順に使うときの正規化経路

[ResearchNormalization.lean](../Foundation/Logic/Polygraph/ResearchNormalization.lean) で、任意の型付き配線配置 `f : a → b`, `g : d → e`, `h : b → c`, `k : e → j` を配線に戻し、最初に `f ⊗ g` を、次に `h ⊗ k` を実行する図を扱う。入力の反復利用や破棄も許す。ここでの配線は決定的で、確率計算の再実行は含まない。

## 二経路の比較

- `separate` は各テンソルを展開して左右の入力への射影を各配置に織り込み、二つの結果を既存の `seqNormal` で合成する。
- `together` は両テンソルを展開して左と右に分配する。各枝で必要な成分を選択し、`f` と `h`、`g` と `k` をそれぞれ先に合成してから、入力への射影を織り込む。

`ExpansionCritical.Horizontal.interchange` はこれらの経路の間に `ExpansionCritical.Cell` を構成する。既存の[31種類の局所図式](../Foundation/Logic/Polygraph/StructuralCartesianExpansionCritical.lean)を使う。呼び出し側から両経路の比較証拠を受け取る必要はない。

まず `liftCompare` が、単一の出力位置についての既存の比較を任意の出力配置へ帰納的に広げる。`branch` はこの比較と射影を含む代入の比較をつなぎ、`paste` が左右の証拠を分配の自然性で合成する。終点の型を揃える補正は `adjust_count` により書き換え葉数がゼロである。

## どちらの経路が短いか

`interchange_count` と `prefer_together_iff` が比較するのは、書き換え経路の `Step` の個数である。形状 `x` について、`L(x)` は積の節点と単位型の葉の総数、`A(x)` は原子的な葉の総数とする。

```text
stepCount(separate) + 6
  = stepCount(together) + L(b) + L(e) + 2 × (A(c) + A(j))
```

右辺の加算項が6を超えると、各枝で先に代入する経路が短い。例えば中間型と最終型がすべて原子なら加算項は4で、個別の正規化が2ステップ短い。中間型を原子とし、各枝が原子を二つずつ出力する場合は加算項が8で、各枝で先に代入する方が2ステップ短い。

ここで数えた量には、高次の比較証拠の大きさ、Leanでの検査時間、暗号プログラムの実行費用は含まれない。成分がすでに配置として与えられたときの結果である。任意の生の配線に対する `normalizeCell` との比較、再正規化経路の冪等性、混合規則全体の完全性は別途証明が必要になる。

## 検証

```sh
lake build Foundation.Logic.Polygraph.ResearchNormalization
```
