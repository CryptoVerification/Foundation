# SQIsign の数学的基礎と証明条件

`import Foundation.Isogeny.SQIsign` で以下の定理を利用できます。名前空間は `SQIsign` です。
節・式・アルゴリズムの番号は [SQIsign 公式仕様 v3.0](https://sqisign.org/spec/sqisign-20260901.pdf) に従います。
各結果の前提は Lean の定理引数に現れます。実際の鍵生成から署名までを通す具象インスタンスは未完成です。

## 1. 四元数整環と Deuring 対応

[Order](../Foundation/Isogeny/SQIsign/Order.lean) は表3の基底を有理四元数環に埋め込み、
積・共役についての閉性、被約ノルムの乗法性、ノルムとトレースの整性を証明します。
[Quat.maximal](../Foundation/Isogeny/SQIsign/Maximal.lean) はこれを含み全元の被約ノルムと
トレースが整数になる部分環が元の整環に一致することを示します。基底とのトレースの積から
分母を制限し、$p ≡ 3 \pmod 4$ とノルムの整性から残る分母 $p$ を消去します。

[Deuring.closed](../Foundation/Isogeny/SQIsign/Deuring.lean) は左イデアルの共通核と部分群の
零化イデアルによる反変対応を、二重適用で元に戻る対象について証明します。
`descends` は加法群の商を通る一意分解です。開始曲線の幾何学的自己準同型環と
$O_0$ の同型、適切なイデアルすべての閉性、イデアル類と超特異曲線の同型類の全単射は未証明です。

## 2. 標本化と鍵生成

- [Sampling](../Foundation/Isogeny/SQIsign/Sampling.lean) の `root_exists` は任意の奇素数 $N$ で
  $r^2+4x^2+p ≡ 0 \pmod N$ の解があることを示します。`proposal` はアルゴリズム4.71の
  平方根を与えた後の符号の両分岐で、範囲とノルム合同式を保証します。
- [Inert](../Foundation/Isogeny/SQIsign/Inert.lean) と [Index](../Foundation/Isogeny/SQIsign/Index.lean)
  は4.66の4列から作る格子と左イデアルの両方向の包含、座標の一意性、加法商と
  $(ℤ/Nℤ)^2$ の同型を証明します。`uniform_mass` は4.78をこの基底と独立一様な係数で実行した
  場合の各出力の確率 $(2b+1)^{-4}$ を与えます。
- [Deuring.from_proposal](../Foundation/Isogeny/SQIsign/Counters.lean) はこの形式のイデアルと
  同じ核を持つ幾何学的全射、フロベニウスとの可換性、後述の条件から、指数 $N^2$ と
  有理点上の鍵写像、移送した基底、公開鍵バイト列と秘密行列の整合性 `Key.Issued` を導きます。

仕様3.22では4.71の後に4.79を実行して4.81を完成させます。48バイトのシードからの乱数生成、
同値イデアルへの変換とその偏り、4.149のノルム方程式、4.150による具体的な全射の構成が残ります。

## 3. 商の指数とヒント探索

[Frobenius](../Foundation/Isogeny/SQIsign/Frobenius.lean) は $j^2=-p$ を証明します。
幾何学的点への作用で $j^2$ が二次拡大体のフロベニウスを与えるとき、可換な全射を通じて
商の有理点すべてが $p+1$ 倍で零になります。これは指数が $p+1$ を割るという結論です。

[Hints.guard_sum](../Foundation/Isogeny/SQIsign/Counters.lean) は $u^2=1+h^2$ の解を
$u+h$ に単射で写し、分母の指標和が非正であることを示します。
$h=1,\ldots,p-1$ について、分母の指標を $g_h$、候補が曲線上に持ち上がるかを測る
指標を $t_h$ とします。`count_lower` と `Estimates.witness` により、
$\sum t_h ≥ -ε$、$\sum g_h t_h ≤ ε$、$2ε < p-1$ なら4.94の探索は成功します。
許容曲線すべてについて後二つの指標和に必要な評価を与えることが残ります。

## 4. テータ座標と偏極

[Theta](../Foundation/Isogeny/SQIsign/Theta.lean) と
[Montgomery](../Foundation/Isogeny/SQIsign/Montgomery.lean) は Hadamard 変換の二重適用、
通常座標と双対座標の整合、4.125の非特異性、4.126の6通りの行列による非零性の保存、
4.127〜4.129の積の判定と射影的再構成を扱います。一般点でも $(0,0,0,t)$ は拒否します。
[Factors](../Foundation/Isogeny/SQIsign/Factors.lean) では逆写像の列と双対に関する次数の等式から
行の次数和と単射性を導きます。係数の比較による代表選択、テータ同種写像列の幾何学的実現、
主偏極の保存と座標の正規化は未証明です。

## 5. 特殊健全性と署名分布

[Path.of_chain](../Foundation/Isogeny/SQIsign/Openings.lean) はチャレンジの商に奇数次数の応答を
合成します。`Path.distinct` は比較写像がスカラーならチャレンジの核が一致することを示します。
`Comparison.valid` は補題8.1.2の非スカラー性と次数上界 $p^4$ を導きます。
`checked` は任意の受理対に対し、同じコミットメントに至る経路と比較写像の効率的表現を
供給できることを要求します。正直な出力だけの検査ではこの条件を満たせません。

[Correspondence](../Foundation/Isogeny/SQIsign/Signer.lean) はコミットメントで条件付けた秘密状態を
保持します。すべての到達可能な鍵・コミットメントと各チャレンジについて、実応答と図4の
ヒントからの模擬応答を同時に標本化し、正規化後の不一致確率を $ε$ 以下にできると仮定します。
応答候補が空の分岐も含みます。`privacy` は同一鍵での $q$ 回分の識別差を $qε$ 以下に抑え、
`bound` が古典 ROM の上界に反映します。実際の応答標本器に関するこの結合の構成が残ります。

## 6. 量子ランダムオラクル

[Adaptive](../Foundation/Isogeny/SQIsign/Adaptive.lean) は測定後の各分岐の状態の質量に応じて
古典的な署名器の置換誤差を評価します。[Correspondence.quantum](../Foundation/Isogeny/SQIsign/Quantum.lean)
は型付きの署名ゲームで、量子ハッシュ問い合わせが最大 $q$ 回、古典署名要求が最大 $s$ 回なら

$$
\Pr[\mathrm{EUF\text{-}CMA}] \le (2q+1)^2\,\mathrm{publicWin} + sε
$$

を与えます。公開模擬器は元のハッシュ表を固定し、コミットメントを選んでから
その位置のチャレンジに対応するヒントを標本化します。独立な一様チャレンジでの
シミュレーションだけではこの置換を正当化できません。

`Geometry.public_secure` は両問い合わせ回数が多項式で、不一致確率とこの公開模擬器付きの
量子識別成功率がともに無視可能なときに適用できます。公開模擬器は理想的なオラクルです。
その実行効率、識別仮定の古典 OneEnd 仮定からの導出、ゲート数を含む一様 QPT 機械への
接続、量子的な重ね合わせ署名要求はこの定理の範囲外です。
