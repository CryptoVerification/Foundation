# 境界長3の既存図式で比較できる8規則

[ResearchBoundedBasis.lean](../Foundation/Logic/Polygraph/ResearchBoundedBasis.lean) で、18規則のうち次の8規則から作る**任意の並行な二経路**を比較した。配線そのものは既存の型付き `Wire` の全構文を許す。制限するのは実際に適用した書き換えの種類である。

| `Root.code` | 許す根規則 |
|---|---|
| 0, 1, 2 | 逐次合成の結合則、左単位則、右単位則 |
| 10, 11, 12 | 交換配線、結合配線、逆結合配線の展開 |
| 15, 16 | 左右の逆単位配線の展開 |

これらを逐次合成と並列合成の左右どちらにも任意の深さで適用できる。経路の接続、逆転、往復を許し、終点が正規形である必要もない。

## 証拠の構成

`BoundedBasis.check` は既存の `ProofTrack` を走査して各根の番号を確認する。始点と終点が同じ経路 `s,t` について、両方が検査を通れば `checkedCompare s t hs ht` が [CategoryCritical.Cell](../Foundation/Logic/Polygraph/StructuralCartesianCategoryCritical.lean) を返す。比較証拠の構成に新規の生成図式は加えていない。既存の23形式にはこの部分系が必要としないものも含まれる。

1. `Move.decreases` は前向きの各規則で自然数の重みが厳密に減少することを証明する。逐次合成では左の重みの2倍と右の重みの和に1を足し、並列合成では両者の和に1を足す。展開対象の定数は200、その他の定数は1とした。200は展開後の構文を上回る値で、実行時間を表さない。
2. `resolve` は同じ始点から出る任意の二手について、合流先、双方の前向きの続き、実際の高次比較を構成する。根同士や入れ子の競合には五角形や単位の図式を使う。引数内の変化には自然性を、独立な位置には交換を使う。同じ側の奥での競合は再帰的に解決して周囲の文脈へ戻す。
3. `pushOne` と `push` はこの局所比較を重みに関する帰納法で接続する。正規形へ向かう経路の最初の一手を別の任意の一手に変更し、その続きを構成できる。`compareTerminal` が同じ正規形へ向かう二経路を比較する。
4. `reduce` が始点から正規形への具体的な経路を見つける。`transport` はその経路を正逆両方向へ移すため、逆転を含む二経路も同じ正規形への続きを得る。続き同士を比較し、共通の末尾を消去すると `compare` を得る。

前回の[正規化相対の完成](research-structural-completion.md)で扱った長い正規化図式は、ここでは生成図式にも分割の入力にも使っていない。

## 境界の測定

`peakWidth` は比較証拠に現れる各生成図式について、左右両方の境界の `Step` 数を数え、最大を取る。`checked_bound` はこの値が3以下であることを保証する。`pentagon_width` は局所五角形の値3を、`exchange_width` は独立な並列書き換えの交換の値2を証明する。Lean の `#eval` で次の例も確認した。

| 入力 | 比較証拠の最大境界長 |
|---|---:|
| 恒等配線4本の結合順序を変える二経路を `checkedCompare` で比較 | 2 |
| 単位型の破棄配線4本で同じ二経路を比較 | 3 |
| 後者の片方を進み、もう片方を逆に戻ったループと恒等経路を比較 | 3 |

この差は正規化中に利用される図式の違いを示す。3があらゆる証明法での最小値かどうかは判定していない。境界長の上限から、比較証拠全体の大きさや検査時間の上限は直ちには得られない。

### 測定例の再実行

次を `lake env lean --stdin` に渡す。`x` を `Wire.identity (Shape.unit (Atom := Unit))` に置き換えると恒等配線の例になる。

```lean
import Foundation.Logic.Polygraph.ResearchBoundedBasis
open Foundation.Logic.Polygraph
open Foundation.Logic.Polygraph.StructuralTransport
open Foundation.Logic.Polygraph.StructuralTransport.Cartesian
open Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher
open BoundedBasis
def x := Wire.discard (Shape.unit (Atom := Unit))
def left : ProofTrack (.seq (.seq (.seq x x) x) x) (.seq x (.seq x (.seq x x))) :=
  CategoryCritical.two (CategoryCritical.associate (.seq x x) x x)
    (CategoryCritical.associate x x (.seq x x))
def right : ProofTrack (.seq (.seq (.seq x x) x) x) (.seq x (.seq x (.seq x x))) :=
  CategoryCritical.three (.seqLeft (CategoryCritical.associate x x x) x)
    (CategoryCritical.associate x (.seq x x) x) (.seqRight x (CategoryCritical.associate x x x))
#eval peakWidth (checkedCompare left right rfl rfl)
#eval peakWidth (checkedCompare (Track.comp left (.inv right)) (.refl _) rfl rfl)
```

## 残る範囲と検証

対象外の番号は3–9、13、14、17である。特に複製の展開9をそのまま前向きに許すと、展開先の内部で再び複製を展開できる。[既存の無限列](../Foundation/Logic/Polygraph/StructuralCartesianRewriting.lean)が示す通り、この方向で全ステップに対する減少量を取る方法には限界がある。全18規則の有界な完全基底の存在と非存在はともに未解決である。

`lake build Foundation.Logic.Polygraph.ResearchBoundedBasis` が成功した。`#print axioms` で確認した `bounded_complete`、`checkedCompare`、`checked_bound` の依存は `propext`、`Classical.choice`、`Quot.sound` だった。`pentagon_width` と `exchange_width` は `propext` のみだった。
