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
[Deuring.inverse](../Foundation/Isogeny/SQIsign/Inverse.lean) は、$N$ と $2p$ が互いに素で
位数 $N$ の点が一つあれば、4.66の合同条件を満たすイデアル $I$ について
$\operatorname{Ann}(\ker I)=I$ を示します。`torsion_exact` は $N$ ねじれ全体を零にする元が
$N O_0$ の元に限ることを、4座標を取り出して証明します。

[Start](../Foundation/Isogeny/SQIsign/Endomorphisms.lean) は代数閉体上の開始曲線
$y^2=x^3+x$ の点に対し、$i(x,y)=(-x,uy)$（$u^2=-1$）と
$π(x,y)=(x^p,y^p)$ の加法性、$i^2=-1$、$iπ=-πi$、2ねじれ上で $i+π=0$ を示します。
[Halving](../Foundation/Isogeny/SQIsign/Halving.lean) は倍写像の全射性を座標から証明します。
[Start.embedding](../Foundation/Isogeny/SQIsign/Faithful.lean) は、ある整数 $t$ について
$π^2+[p]=[t]π$ という関係が存在すると仮定し、$π^2=[-p]$ を導いて
$O_0$ の幾何点群への忠実な作用を構成します。フロベニウスの特性方程式の存在、
代数的自己準同型環全体との同型、イデアル類と超特異曲線の同型類の全単射が残ります。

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

[Trial](../Foundation/Isogeny/SQIsign/Trial.lean) は4.79の標本を受け取り、
4.45の原始化、ノルムの除算、互いに素かの検査、共役、4.67の直接変換を行います。
4.45で零入力は明示的に拒否します。成功した標本から取り除く係数の最大公約数と $N$ が
互いに素なら、原始化後の $β$ も $I$ に属します。$m=\operatorname{nrd}(β)/N$ とすると
`trial_spec` は返された2座標が表すイデアルが
$J=\langle\bar β,m\rangle=I\bar β/N$ と一致することを示します。
$N$ と $m$ は共通因子を持ってもよく、どちらも3の例を
[回帰テスト](../Foundation/Examples/Isogeny.lean)に含めています。
[Quat.inert_norm](../Foundation/Isogeny/SQIsign/IdealNorm.lean) は標数と互いに素な正の法で
Fact 20 の被約ノルムを最大公約数の形で証明します。

[Retry](../Foundation/Isogeny/SQIsign/Retry.lean) は各回独立で同じ法則の試行を扱います。
1回の失敗確率が $f$、特定の出力の確率が $u$ のとき、上限 $k$ 回での失敗確率は $f^k$、
その出力を返す確率は $u\sum_{j=0}^{k-1} f^j$ です。4.67の別の生成元を要する場合も
このモデルでは失敗に数えます。仕様のループは初期値0で上限を含むため、試行回数は上限値に1を足します。

[Deuring.transport](../Foundation/Isogeny/SQIsign/Transport.lean) は $Nm$ 倍が全射なら
二つの幾何点群の商の間に、$[m]P$ の類を $βP$ の類へ送る一意な加法同型を与えます。
[Deuring.sampled_key](../Foundation/Isogeny/SQIsign/KeyMap.lean) は上述の試行で得られる
出力について、元の商写像 $φ$ から、核が $\ker J$ で $ψ(βP)=[m]φ(P)$ を満たす全射 $ψ$ を構成し、
有理点上の写像と基底を経て `Key.Issued` まで導きます。元の全射とその核、フロベニウスとの可換性、
基底の証明書、ヒントなどは定理の引数です。

48バイトのシードと実際の乱数列、基底簡約、4.67の代替生成元、原始化の互いに素という条件の一般的な保証、
実際の標本化の偏り、4.149のノルム方程式、4.150で最初の商写像を具体的に構成する証明が残ります。

## 3. 商の指数とヒント探索

[Frobenius](../Foundation/Isogeny/SQIsign/Frobenius.lean) は $j^2=-p$ を証明します。
幾何学的点への作用で $j^2$ が二次拡大体のフロベニウスを与えるとき、可換な全射を通じて
商の有理点すべてが $p+1$ 倍で零になります。これは指数が $p+1$ を割るという結論です。

[Hints.nonsquare_search](../Foundation/Isogeny/SQIsign/Hints/Existence.lean) は
$A$ が非平方なら4.94の探索が成功することを、指標和の仮定なしで証明します。
全候補が失敗すると、二次曲線の点から $p$ 個の元を $p-1$ 個の非零元に単射で写せるという矛盾が生じます。

$A$ が平方の分岐では、[Hints.guard_sum](../Foundation/Isogeny/SQIsign/Counters.lean) は $u^2=1+h^2$ の解を
$u+h$ に単射で写し、分母の指標和が非正であることを示します。
$h=1,\ldots,p-1$ について、分母の指標を $g_h$、候補が曲線上に持ち上がるかを測る
指標を $t_h$ とします。`count_lower` と `Estimates.witness` により、
$\sum t_h ≥ -ε$、$\sum g_h t_h ≤ ε$、$2ε < p-1$ なら4.94の探索は成功します。
平方の分岐に入る許容曲線すべてについて後二つの指標和に必要な評価を与えることが残ります。

## 4. テータ座標と偏極

[Theta](../Foundation/Isogeny/SQIsign/Theta.lean) と
[Montgomery](../Foundation/Isogeny/SQIsign/Montgomery.lean) は Hadamard 変換の二重適用、
通常座標と双対座標の整合、4.125の非特異性、4.126の6通りの行列による非零性の保存、
4.127〜4.129の積の判定と射影的再構成を扱います。一般点でも $(0,0,0,t)$ は拒否します。
[Factors](../Foundation/Isogeny/SQIsign/Factors.lean) では逆写像の列と双対に関する次数の等式から
行の次数和と単射性を導きます。
[Theta.orbit](../Foundation/Isogeny/SQIsign/Orbit.lean) は $ab\ne 0$、$a^4\ne b^4$ のとき、
4.126の6候補が同じ j 不変量を持つ非特異な Montgomery 係数を尽くすことを三次式の因数分解で示します。
[Theta.select](../Foundation/Isogeny/SQIsign/Selection.lean) は定義4.2.1の順序で虚部、実部の順に
比較し、同値では先の候補を残します。`selected` は変換行列の有効性と係数の非特異性、
`invariant` は代表係数の一意性を与えます。`canonical` は両曲線がこの手順で正規化されていれば、
次数1での j 不変量の一致から `Polarized.canonical` の条件を導きます。
テータ同種写像列の幾何学的実現、主偏極の保存と、すべての入出力が実際にこの正規化を通ることは未証明です。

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

[Kani.Packing.canonical](../Foundation/Isogeny/SQIsign/Canonical.lean) は共通の Kani 図式と
ヒントから復元した基底の下で、中間のコミットメント基底と2回の符号選択を消去し、
正規化した行列が一意になることを示します。
[Arithmetic.Joint.correspondence](../Foundation/Isogeny/SQIsign/Joint.lean) は、正規化前の応答を
同時に標本化して共通の図式と公開ヒントが得られない確率を $ε$ 以下に抑えれば、
上記の `Correspondence` を構成します。実際の標本器についてこの確率評価が必要です。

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

[Arithmetic.Joint.quantum](../Foundation/Isogeny/SQIsign/Stationary.lean) はさらに、
`WalkLaw` の分布の実現と混合評価を用いて、公開模擬器のコミットメントに定常分布を使います。
$b$ をチャレンジのビット数とすると、上界は次のようになります。

$$
\Pr[\mathrm{EUF\text{-}CMA}] \le (2q+1)^2\,\mathrm{publicWin}_{\mathrm{stat}}
  + s\bigl(ε + 2^{-(b+1)}\bigr).
$$

`Arithmetic.Joint.secure` は $b$ が最終的に安全性パラメータ以上で、問い合わせ数が多項式、
$ε$ と定常分布での公開模擬器付き識別成功率が無視可能なら、署名ゲームの成功率も無視可能と示します。
この識別成功率の仮定と `WalkLaw` の混合評価自体は証明していません。
