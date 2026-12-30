# 有限の混合規則から代表と比較証拠を計算する

[Ground.fromList](../Foundation/Crypto/Logic/Polygraph/ResearchMixedRepresentatives.lean) は、同じ型の左右の具体的な回路を列挙した任意の有限規則集から、全回路に対する `MixedCompletion.Representatives` を構成する。各回路は有限の構文木とする。配線の18法則は自動的に含まれる。箱の名前とポートの原子型には[構文等値を決定する](../Foundation/Crypto/Logic/Polygraph/ResearchCircuitEquality.lean)ための等値判定を要求する。これらの型自体は無限でもよい。元の規則を停止する向きにそろえたり、合流性を先に証明したりする必要はない。

- `search original ids all p q` は始点と終点から書換え経路を返す。規則名のリスト `ids` には重複を許し、`all` は全規則名の収録を保証する。`search_iff` は成功と経路の存在の同値を与える。
- `MixedCompletion.compare (Ground.fromList original ids all) x y` は同じ両端を持つ二つの既存の経路を比較する。使用する図式の形式と内部条件の扱いは[混合体系の比較](research-completion.md)と同じである。
- 経路には規則の逆向きの利用を許す。片方向だけでの到達可能性、明示されていない確率的同値、すべての変数代入にわたる規則族を決定するものではない。回路内の任意の位置には規則を適用できる。

## 合同閉包の構成

1. **有限表の準備**　`domain` は各規則の左辺と右辺、それぞれの全部分回路を列挙する。配線の内部は一つの葉として扱う。最初は各項を自身の代表とし、代表への経路を反射律で初期化する。
2. **等式の反映**　規則の両辺の代表が異なれば、片方の代表をもう片方に統合する。`merge` は両辺から従来の代表に至る経路と、この規則の一歩を合成する。変更前の経路を逆向きに使うのは証明上の操作である。
3. **文脈による等式の反映**　`key` は配線の葉だけを正規化し、箱の名前を保ち、逐次合成と横合成では直下の二項を現在の代表に置き換える。キーが一致する二項の代表が違えば、両方から同じキーに至る経路を使って統合する。統合ごとに再検査し、どちらの違いもなくなれば終了する。
4. **有限表の外への拡張**　`output` は入力木を葉から順に処理する。処理した子から組み立てたキーが表にあればその代表を返し、なければそのまま返す。返した代表の内部は再処理しない。これにより自己参照する等式を含んでいても入力木に沿って計算できる。

`merge_smaller` は表内の異なる代表の数が各統合で厳密に減ることを証明する。初期の相異なる部分回路が $n>0$ 個なら統合は高々 $n-1$ 回であり、空の表では一度も生じない。実装は各回に表の直積を走査し得る。統合回数から総実行時間や証拠長の線形上界は導けない。

`lookup_key` はキーが複数の表項に当たっても代表が一致することを、`agrees` は表に含まれる部分回路の再帰的な出力が表の代表に一致することを示す。これで各規則の両端で出力が等しくなる。さらに、出力を作る各構成子が子の出力だけに依存するので、任意の深さの文脈にも一致が伝わる。`path` が任意の入力から出力までの経路を与える。したがって代表の一致から実際の経路を取り出せ、逆に任意の経路は代表を変えない。

## 循環を含む四規則での検証

$F(x)$ を箱または回路 $x$ に恒等配線の葉を逐次合成する操作とする。混合回路の逐次合成と配線内部の逐次合成は別の構成子である。例の規則は $0=1$、$F(0)=2$、$F(1)=3$、$4=F(4)$。番号は箱の名前を表す。従来の `Expansion` は箱4の展開結果が自分自身にさらに一段を加えた構文木と一致しなければならない。`Example.noExpansion` は左の枝の深さを数えてこの不可能性を示す。

次のコードを `lake env lean --stdin` で実行した。前三行の結果は順に `true`、`false`、`true` で、第四の `true` は表にない回路 $F(2)$ と $F(3)$ の比較である。最後の結果は `some (282, true)`。自動生成した経路と手で与えた経路を比較すると、高次証明の構成子が282個あり、途中で使った規則の条件名 `false` が証拠に残る。条件名はブール値の識別子であり、条件自体の真偽は別に検証する。構成子数には境界の長さや検査時間を含めていない。

```lean
import Foundation.Crypto.Logic.Polygraph.ResearchMixedRepresentatives

open CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.Example

#eval (run (.box 2) (.box 3)).isSome
#eval (run (.box 3) (.box 4)).isSome
#eval (run (post (post (post (.box 4)))) (.box 4)).isSome
#eval (run (post (.box 2)) (post (.box 3))).isSome

open CryptoLogic.Polygraph.MixedCircuit
open CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion
def manual : Walk catalogue (.box 2) (.box 3) :=
  .comp (.inv (.step (boxStep (original := catalogue) 1)))
    (.comp (.step (.seqLeft (boxStep (original := catalogue) 0) (.wire (.identity port)))) (.step (boxStep (original := catalogue) 2)))
#eval (run (.box 2) (.box 3)).map fun x =>
  let h := CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.compare reps x manual
  (PresentedCell.constructorCount h, decide (false ∈ PresentedCell.support h))
```
