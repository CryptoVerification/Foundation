# 型付き配線の18規則に対する正規化相対の完成

[ResearchStructuralCompletion.lean](../Foundation/Logic/Polygraph/ResearchStructuralCompletion.lean) の `StructuralCompletion.compare first second` は、同じ始点と終点を持つ任意の二つの `ProofTrack` に対して比較証拠 `Four Generator first second` を構成する。対象は[純粋配線の18根規則](../Foundation/Logic/Polygraph/StructuralCartesianPresentation.lean)を任意の深さの文脈で使い、合成と逆向きの移動を許した経路である。比較証拠は計算で構成するデータである。

## 何を有限と数えたか

既存の [normalizeCell](../Foundation/Logic/Polygraph/StructuralCartesianNormalization.lean) が配線 `p` に対して作る経路を `N(p)`、その終点を `P` とする。終点の型を揃える操作は `normalAt` が担う。新しい生成図式は次の22形式で、`Generator.code` が区別する。

| 番号 | 形式 | 比較する経路 |
|---|---|---|
| 0–17 | 既存の根規則 `r : p → q` ごとに1形式 | `r · N(q)` と `N(p)` |
| 18–21 | 逐次合成の左・右、並列合成の左・右の一穴文脈 `C` | `C[N(p)] · N(C[P])` と `N(C[p])` |

各図式は任意の文脈へ配置できる。`placed` はこの閉包を表し、内側の図式の形式番号を引き継ぐ。比較証拠の合成や逆元の消去には既存の `Four` の構造法則を使う。生成図式に任意の経路やループを渡す引数はない。図式内に現れる正規化経路はすべて固定した手続きから決まる。

## 証明の仕組み

1. `contractStep` は規則を適用した位置の深さについて再帰する。根なら根図式を使う。文脈が一段増えると、`under` が目標側の文脈図式を逆に使い、内側の比較を配置し、始点側の文脈図式で閉じる。
2. `contract` は合成と逆向きの移動にも対応し、任意の経路 `w : p → q` について `w · N(q)` と `N(p)` を比較する。
3. `factor` は終点の正規化を打ち消し、`w` を `N(p) · N(q)⁻¹` と比較する。二経路はこの共通の経路を介して比較できる。
4. `idempotent` は正規形の再正規化と恒等経路との高次比較を与える。終点の等しさは既存の `reify_normal` を使う。

全規則の無制限な前向き適用には、複製の展開を繰り返す無限列がある。[unrestricted_not_terminating](../Foundation/Logic/Polygraph/StructuralCartesianRewriting.lean) と上の結果は両立する。証明が必要とするのは固定手続きによる正規化経路と、比較対象として与えられた二つの有限経路である。

## 証拠の大きさと限界

`compare_uses` が数えるのは、この構成が使う生成図式の出現数である。両経路を合わせた書き換え回数を `m`、各回の書き換え位置の深さの総和を `D` とすると、出現数はちょうど `m + 2D` になる。根での書き換えが1回、文脈を一段上がるごとに2回の図式を使う。構造法則、図式の境界、証拠の共有、検査時間はこの数に含まれない。

`unbounded` は一つの根図式でも境界長に定数上限がないことを証明する。単位型の破棄に恒等射を左から `n` 回つないだ配線の正規化は、`tower_count` によりちょうど `2n` ステップになる。この配線の前にさらに一つ恒等射を置き、左単位則を適用する図式の片側は `1 + 2n` ステップになる。

以上は[既存の31形式](../Foundation/Logic/Polygraph/StructuralCartesianExpansionCritical.lean)から独立に定義した、正規化相対の完成である。既存の31形式だけから22形式を導く定理、境界長が一様有界な完全基底の存在・非存在は未決である。混合規則への正規化相対の拡張は[混合回路の比較生成](research-completion.md)で扱う。

## 検証

```sh
lake build Foundation.Logic.Polygraph.ResearchStructuralCompletion
```

対象ビルドが成功した。`#print axioms` による `compare`、`idempotent`、`compare_uses`、`unbounded` の公理依存はすべて `propext` と `Quot.sound` だった。
