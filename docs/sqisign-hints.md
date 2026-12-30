# SQIsign の公開ねじれ基底と 1 バイトのヒント

[SQIsign v3.0 の §4.4.2](https://sqisign.org/spec/sqisign-20260901.pdf#page=58)
に従い、[Algorithm 4.94 と 4.95](https://sqisign.org/spec/sqisign-20260901.pdf#page=59) の
発行、復元、精度変更を [Lean](../Foundation/Isogeny/SQIsign/Hints.lean) で検証しました。
対象は正規化された Montgomery 曲線 $E_A:y^2=x(x^2+Ax+1)$ で、特殊な開始曲線 $A=0$ は除きます。
ヒントの役割は公開基底の計算を短縮することです。ここで扱うヒントは署名の 1 バイトのフィールドです。

## 何が一致するか

- `correct` は発行が成功したすべての結果について、発行したヒントをそのまま渡した場合と、
  [第 6 章の形式](sqisign-wire.md)で 1 バイトに符号化してから読み戻した場合の一致を示します。
- `Ready.exact` は $e_h=0$ のとき、両者の射影座標の組がそのまま一致すると示します。
- `Ready.reduced` は $0<e_h<e$ のとき、復元した基底が発行した基底の
  $2^{e-e_h}$ 倍に対応すると示します。射影座標の倍率は任意です。
  `Certified.unique` により、別の持ち上げで残る自由度は 2 点の同時符号反転だけです。
- `generate` は範囲内のどこかに条件を満たすカウンタが一つでもあれば、発行が成功して
  `correct` と同じ保証が得られると示します。最初の候補を事前に知る必要はありません。

```lean
import Foundation.Isogeny.SQIsign.Hints

open Isogeny Isogeny.Modulus SQIsign SQIsign.Hints
open scoped SQIsign.Hints.Example

example {p : Nat} [Modulus p] {A : K p} {k c e t : Nat}
    (M : Maximal A k c) (nz : A ≠ 0) (le : e ≤ k + 1) (lt : t < e)
    {U : Triple p} {v : Wire.Hint} (out : toHint A e t = some (U, v)) :
    Agrees M.regular e t U v :=
  correct M nz le lt out

example :
    (fromHint Example.A 2 (Wire.unpack 5)).map
      (fun z => (affine z.r, affine z.s, affine z.d)) =
    some (⟨5, 0⟩, ⟨6, 0⟩, ⟨2, 5⟩) :=
  Example.read
```

## 基底の構成

1. [候補の探索](../Foundation/Isogeny/SQIsign/Hints/Search.lean)はカウンタを 1 から増やします。
   係数 $A$ が平方なら $1+h^2$ が基礎体で非平方となる $h$ を選び、$x=-A/(1+ih)$ とします。
   非平方なら $x=hA$ とします。曲線上に点がある最初の候補を採用します。
   $h<128$ のときだけ $2h+h_A$ を格納し、それ以外は 0 として復元時に再探索します。
   任意の受信ヒントでも、復元に成功した初期 2 座標は共通の二次ツイスト上にあります
   （`recover_twist`）。この性質だけでは位数は確定しません。
2. [有理点群の構造](../Foundation/Isogeny/SQIsign/Hints/Torsion.lean)から 2 冪ねじれの点数、
   2 による割り切れ性、残る二つの 2 ねじれ点の存在を導きます。
   [2 降下の計算](../Foundation/Isogeny/SQIsign/Hints/Descent.lean)で、候補 $P,Q$ と
   $P+Q$ はいずれも有理点の 2 倍にならないことを示します。この 3 点が最後の層で非零なので、
   [余因子倍した 2 点の独立性](../Foundation/Isogeny/SQIsign/Hints/Basis.lean)が従います。
3. $P+Q$ の $x$ 座標は平方です。$(0,0)$ で商を取った曲線に関する
   [双対写像の座標関係](../Foundation/Isogeny/SQIsign/Hints/Dual.lean)と倍算との両立性から、
   この和の最後の層が $(0,0)$ と分かります。最後の層では $P-Q$ も同じ点に移ります。
4. [Algorithms 4.84–87](../Foundation/Isogeny/SQIsign/Hints/Ladder.lean) の
   倍算、差分加算、ラダーを mathlib の楕円曲線群の演算に対応させました。
   無限遠点では $Z=0$ と $X\ne0$ の両方を要求し、$(0:0)$ を除外します。
5. [Algorithm 4.35](../Foundation/Isogeny/SQIsign/Hints/Root.lean) の平方根の符号は
   復元結果に影響します。基礎体の非零元 $c$ に対し
   $\operatorname{Fp2SQRT}(c^4 z)=c^2\operatorname{Fp2SQRT}(z)$ を証明しました。
   [射影差分](../Foundation/Isogeny/SQIsign/Hints/Difference.lean)では共役による補正と
   $p\equiv7\pmod 8$ で 2 が平方という性質を使い、Algorithm 4.94 の 25–26 行の
   選択が低精度で計算し直した Algorithm 4.92 の選択と一致すると示します。
6. [最後の入れ替え](../Foundation/Isogeny/SQIsign/Hints/Rotation.lean)で、
   $(x_R,x_S,x_{R\pm S})$ を $(x_R,x_{R\pm S},x_S)$ の順にします。
   新しい基底は $E_A[2^e]$ のすべての有理点を一意に表せます。第 2 生成点の最後の層は
   $(0,0)$ です。[challenge](../Foundation/Isogeny/SQIsign/Hints/Correct.lean) は
   第 1 生成点に第 2 生成点の任意の倍数を加え、仕様どおり 4 倍したとき、
   残る位数と最後の非零点の $x\ne0$ を保証します。

## 仮定と検証例

`Maximal` は $p+1=2^{k+1}c$、$c$ が奇数、$k\ge2$、$A^2\ne4$ に加え、
$E_A(\mathbf F_{p^2})$ の位数が $(p+1)^2$ であることと、元の曲線と $(0,0)$ で商を取った曲線の
有理点群がいずれも $p+1$ 倍で消えることを仮定します。既知の基底や探索の出力の独立性は仮定していません。
探索は非零の剰余を一巡した時点で打ち切り、見つからなければ `none` を返します。
任意の適格な曲線での候補の存在、実装の実行時間、任意の受信ヒントの位数検査は別の証明課題です。

[Example](../Foundation/Isogeny/SQIsign/Hints/Example.lean) では $p=7,A=1$ に対して上記の群の仮定を
すべて証明しました。ヒントは `0x05` です。3 ビット精度で発行する第 2 座標は、
調整なしでは $3+3i$、2 ビットへの調整を指定すると $6i$ です。復元側は
$(5,6,2+5i)$ を得ます。両方の候補分岐と 0 へのフォールバックにも計算テストがあります。
この小さな体は機能検証専用で、これらの結果から署名の偽造困難性は導きません。
