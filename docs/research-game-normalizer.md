# ゲーム証明の括弧と恒等経路を自動で比較する

[ResearchGameNormalizer.lean](../Foundation/Crypto/Logic/Polygraph/ResearchGameNormalizer.lean) の `solve p q` は、型付きの二経路の括弧付けと恒等経路の挿入だけが違うとき、比較の導出を返す。有限の経路であれば、同じラベルを何度使っても、元のグラフに閉路があってもよい。共通の終点からさらに進む必要はない。

例えば、同じ頂点を回る二つの操作を `true` と `false` で表す。以下の例を [実装の Test 節](../Foundation/Crypto/Logic/Polygraph/ResearchGameNormalizer.lean) で Lean が検査する。

| 一つ目 | 二つ目 | 結果 |
|---|---|---|
| `(true ; id) ; false` | `id ; (true ; false)` | 比較証拠を返す |
| `(true ; id) ; false` | `false ; true` | 拒否する。課金の多重集合は同じでも、操作の順序が異なる |

## 使い方

```lean
import Foundation.Crypto.Logic.Polygraph.ResearchGameNormalizer

open CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.ResearchGameNormalizer

#eval (solve Test.left Test.right).isSome
#eval (solve Test.left Test.swapped).isSome
#eval (solve Test.left Test.right).map moves
```

順に `true`、`false`、`some 8` を得る。ラベルの等値判定だけで比較できる。頂点、確率核、仮定、課金の等値判定は実行しない。

## どこまで完全か

`word` は左から右への原子の列を作り、`normal` は同じ列を右結合して末尾に恒等経路を一つ置く。二経路の原子列が一致すれば、終点と原子列から定まる構文木は一致する。`pushCell` は接尾辞を運びながら、合成に結合則、恒等経路に左単位則、原子に反射律を使う。右単位則で接尾辞を導入し、二つの正規化の片方の**比較**を逆向きに貼り合わせる。確率的な操作自体は逆転しない。

- `Structural` は [Cell](../Foundation/Crypto/Logic/Polygraph/GameProofHigher.lean) の追加規則の添字型を `Empty` に固定する。したがって任意の二経路の比較を入力として渡す余地はない。
- `word_eq` は、許されたどの比較も原子列を保存することを示す。`complete` は比較可能性と正規形の一致を同値とし、`solve_iff` は実際の関数が成功することと比較可能性を同値とする。`idempotent` は正規形を再度正規化しても変化しないことを示す。
- `needs_exact` は比較に必要な条件集合が左右それぞれと一致することを示す。`Cell.charge_eq` が課金の多重集合の一致を与える。既存のモデルと左の条件の証明を `realize` に渡せば [Cell4](../Foundation/Crypto/Logic/Polygraph/GameCoherence.lean) が得られ、`Cell4.sound` から全入力での確率核の一致と損失の一致を取り出せる。
- `compare_moves` は生成した証拠の結合則と単位則の適用数が両入力の合成節点数と恒等節点数の合計に 2 を加えた値になることを示す。これはこの生成法の適用数であり、最小値、証拠のバイト数、実行時間の測定ではない。

直接 [Path](../Foundation/Crypto/Logic/Polygraph/GameCoherence.lean) を扱う場合は `Raw.comparePaths p q rfl` で、正規形が定義上等しい式を比較できる。異なる型の中間状態を通る例が `Raw.regroup` である。`Raw.comparePaths_pure` は生成した比較に意味論的な根拠を直接受け取る `Cell4.generator` が含まれないことを示し、`Raw.pure_iff` はこの制限での完全性を示す。任意の生の確率核の等値は決定していないため、直接の API では正規形の一致の証明を要求する。

[既存の終端戦略](../Foundation/Crypto/Logic/Polygraph/GameProofNormalization.lean) は減少する順位と各分岐の合流証拠を使って異なる原子列も扱う。今回の比較器が拒否した場合にも、個別の交換則や意味論的な定理があれば比較できる可能性は残る。将来、より広い規則の局所比較の前後で現れる括弧の差を、この比較器で自動的に解消できる。
