# SIKE の公開曲線と生成点

[SIKE 仕様書](https://sike.org/files/SIDH-spec.pdf) の非圧縮版 4 水準について、公開定数を
[Lean で検証](../Foundation/Isogeny/SIKE/Public.lean)しました。
SIKE は撤回済みです。この検証は仕様の数学的な整合性を対象とし、安全性を主張しません。

| 仕様の表 | 水準 | 2 冪の指数 | 3 冪の指数 | 点数と基底 | 生成点の追加条件 |
|---|---|---:|---:|---|---|
| §1.6.1 | SIKEp434 | 216 | 137 | `P434.verified` | `P434.shape` |
| §1.6.3 | SIKEp503 | 250 | 159 | `P503.verified` | `P503.shape` |
| §1.6.5 | SIKEp610 | 305 | 192 | `P610.verified` | `P610.shape` |
| §1.6.7 | SIKEp751 | 372 | 239 | `P751.verified` | `P751.shape` |

各水準の `verified.exponent` は、すべての有理点を零にする自然数が $p+1$ の倍数であることと、
その逆を示します。基底の合成と群の指数には SQIsign と[共通の定理](../Foundation/Isogeny/Torsion/Product.lean)を使います。

## 公開定数から群の構造まで

1. [素数の証明](../Foundation/Isogeny/SIKE.lean)と `p % 4 = 3` から、
   二次拡大 $\mathbf F_{p^2}=\mathbf F_p[i]$（$i^2=-1$）を構成します。
   [§1.3.2 の曲線](../Foundation/Isogeny/SIKE/Public/Curve.lean)
   $E_0:y^2=x^3+6x^2+x$ の判別式は $2^9$、$j$ 不変量は $287496$ です。
2. 仕様の各係数を上位から 32 ビットずつ記し、[座標の検査](../Foundation/Isogeny/SIKE/Public/Table.lean)
   で両成分が $p$ 未満であることと、公開された $P,Q$ が非特異点であることを確認します。
   第 3 の座標が mathlib の群における $x(P-Q)$ と一致し、
   §1.2.1 の `SIDH.cfpk` が係数 $6$ を返すことを、分母の非零性も含めて証明します。
3. [2 倍・3 倍の式](../Foundation/Isogeny/SIKE/Public/Projective.lean)を
   §§1.1.6–7 に沿って斉次化し、無限遠点を含む群のスカラー倍に対応させます。
   [反復検査](../Foundation/Isogeny/SIKE/Public/Iteration.lean)では、
   $\ell^{e-1}$ 倍で両方とも有限かつ $x$ 座標が相異なり、
   $\ell^e$ 倍で両方とも無限遠点になることを検査します。
   各判定で $X,Z$ の少なくとも一方が非零であることを要求します。
4. $\ell=2,3$ では最後の非零の層で符号を除いて異なる 2 点は独立です。
   [独立性を全層に持ち上げ](../Foundation/Isogeny/Torsion/Independent.lean)、
   $P,Q,P-Q$ の位数がすべて $\ell^e$ と分かります。
   [§1.3.3 の追加条件](../Foundation/Isogeny/SIKE/Public/Shape.lean)として、
   最後の非零の層で $P_2$ は $(-3\pm 2\sqrt{2},0)$、$Q_2$ は $(0,0)$ に移り、
   $P_3$ は基礎体上にあり $Q_3$ は基礎体上にないことも証明します。
5. [点数の証明](../Foundation/Isogeny/SIKE/Public/Count.lean)では、互いに素な二つの基底を
   足し合わせて位数 $(p+1)^2$ の部分群を作ります。一つの $x$ 座標に対応する点は高々 2 点で、
   無限遠点を加えても $2p^2+1<2(p+1)^2$ です。ラグランジュの定理から群全体の位数が
   $(p+1)^2$ と確定し、各ねじれ部分群の全点が対応する基底で一意に表せることが従います。

## 利用例

```lean
import Foundation.Isogeny.SIKE.Public

open SIKE.Public Isogeny Isogeny.Modulus

example : Nat.card (Points (K P434.p)) = (P434.p + 1) ^ 2 :=
  P434.verified.count

example : addOrderOf (P434.left.first - P434.left.second) = 2 ^ SIKE.p434.two :=
  (orders P434.leftBasis).2.2

example : SIDH.cfpk (P434.three.packet P434.p) = some 6 :=
  P434.right.restore

example : Full P434.rightBasis := P434.verified.right
```

検証の入力は表から転記した整数です。PDF からの転記そのもの、§1.3.3 の探索手順で
最小の候補を選んだこと、圧縮版、実装のバイト列処理は対象外です。
[SIDH と SIKE のプロトコル層](sidh.md)が要求する任意の商曲線や写像の実装も別の課題です。
