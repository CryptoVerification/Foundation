# SQIsign v3.0 の算術と署名の正当性

`import Foundation.Isogeny.SQIsign` から
[公式仕様](https://sqisign.org/spec/sqisign-20260901.pdf) の図3、アルゴリズム 3.7–10、3.19–24 に関係する
代数的な補題と、[署名ゲーム](sqisign.md) への接続を利用できます。

## 公開パラメータと開始曲線

[Parameters](../Foundation/Isogeny/SQIsign/Parameters.lean) で各法の素数性と $p+1=c2^f$ を証明します。
必要な二つの精度が f 以下になることも確認しています。

| レベル | c | f | チャレンジ用の指数 | 応答用の指数 |
|---|---:|---:|---:|---:|
| I | 3 | 324 | 130 | 198 |
| III | 27 | 500 | 194 | 304 |
| V | 17 | 664 | 258 | 402 |

[Curves](../Foundation/Isogeny/SQIsign/Curves.lean) は $i^2=-1$ の二次拡大を具体化します。
開始曲線 $y^2=x^3+x$ では、$n=(p-1)/2$ が奇数なので $(X^2+1)^n$ の n 次係数は 0 です。
CGL と共通の Hasse 係数の定理を使い、フロベニウス跡が p で割り切れることを導きました。
`SQIsign.Field.coordinates` はこの開始曲線を含む係数の型を既存の `Coordinates` に接続します。

## 第4.7節の開始基底と点数

[Base](../Foundation/Isogeny/SQIsign/Base.lean) は仕様表の $x(P_0),x(Q_0),x(P_0-Q_0)$ を直接使います。
各点の y 座標は補助の証人です。二つの曲線方程式と、点の差から得られる第3の座標を Lean が照合します。
`SQIsign.Base.LI.verified`、`LIII.verified`、`LV.verified` で次の結果をまとめて確認できます。

- [射影座標での2倍](../Foundation/Isogeny/SQIsign/Base/Double.lean) を mathlib の群法則につなぎ、
  最後の非零な層で $[2^{f-1}]Q_0=(0,0)$、かつ $[2^{f-1}]P_0$ が別の有限点であることを検証します。
- [独立性](../Foundation/Isogeny/Torsion/Independent.lean) と
  [完全性](../Foundation/Isogeny/Torsion/Full.lean) から、$2^f$ 倍で消えるすべての有理点が
  この基底で一意に表示できます。2倍写像の核は高々4点であることから、各段階の核の大きさを抑えています。
- [精度の変更と奇数次数の写像](../Foundation/Isogeny/SQIsign/Base/Precision.lean) は、
  双対との合成が次数倍になるという等式から独立性を導きます。
  `Verified.challenge` は制限した像基底で作った任意のチャレンジ核の位数を証明します。

`LI.card`、`LIII.card`、`LV.card` はそれぞれ $\#E_0(\mathbf F_{p^2})=(p+1)^2$ を示します。
[点数の決定](../Foundation/Isogeny/SQIsign/Base/Count.lean) には二つの合同式を使います。
超特異性より点数は p を法として 1、独立な基底が存在するため $2^{2f}$ を法として 0 です。
両方の法の積は $2p^2+1$ より大きいので、各 x 座標に高々2点と無限遠点1点を数えた上限の範囲で
値が一意に定まります。任意の公開鍵や補助曲線がこの基底の条件を満たすという主張は含みません。

## 有理点群の全体

`Base.LI.group`、`Base.LIII.group`、`Base.LV.group` から、3 水準とも
$E_0(\mathbf F_{p^2})\simeq (\mathbf Z/(p+1)\mathbf Z)^2$ が得られます。
[群同型](../Foundation/Isogeny/SQIsign/Base/Group.lean)は `Base.Full.coordinates`、
群全体を零にする自然数が $p+1$ の倍数に限るという必要十分条件は `Base.Full.exponent` です。

1. 奇数部分 $c=3,27,17$ に対して、[補助点の対](../Foundation/Isogeny/SQIsign/Base/Cofactor.lean)
   $(x,y),(-x,iy)$ を与えます。これらは公開表の入力を変更せずに群の構造を証明するための証人です。
2. [検査器](../Foundation/Isogeny/SQIsign/Base/Small.lean)は曲線方程式と $c$ 倍の消滅を確認し、
   $0\le a,b<c$ の零対以外について $[a]P$ と $[b]Q$ の射影座標の交差積が非零であることを確認します。
   `Small.sound` がラダーの正当性からすべての自然数係数について独立性を導きます。
   補助点の生成手順を信頼する必要はありません。
3. [互いに素な基底の合成](../Foundation/Isogeny/Torsion/Product.lean)で位数 $(p+1)^2$ の部分群を得ます。
   [各縦線の点数](../Foundation/Isogeny/Torsion/Count.lean)から全点数はその 2 倍未満です。
   よってこの部分群は全体と一致します。この証明では上記の合同式による点数の定理を使いません。

## 鍵生成と公開ヒント

[Algorithm 3.22 の後半](../Foundation/Isogeny/SQIsign/Key.lean) では、生成済みの曲線、
輸送した基底、基底変換の等式から始めます。
`SQIsign.Key.correct` は曲線の位数・指数などの条件と
[ヒント発行](sqisign-hints.md) の成功から、公開鍵バイト列を読んで同じ射影座標の組を復元し、
すべてのチャレンジに対して位数と終端の条件を満たすことを示します。
`Key.store` は各成分を $2^\lambda$ で還元して行列を正規化します。
`Key.kernel` により、変換と正規化でそれぞれ同時符号反転が起きても、秘密側と公開側の生成する部分群は一致します。

[一連の鍵生成条件](../Foundation/Isogeny/SQIsign/Generate.lean)をまとめた `Key.generate` は、
開始曲線からの写像と双対の合成が $d$ 倍で、$d$ が $p+1$ と互いに素である場合に適用できます。
滑らかな鍵曲線での超特異性、点数、指数を導き、ヒント発行と公開鍵バイト列の復元、
同じ符号を選んだ二つの基底の間の行列の一意性、逆変換、秘密側と公開側の全チャレンジ核の一致までを示します。
この互いに素という条件は「奇素数次数」だけからは従いません。
[Algorithm 3.22](https://sqisign.org/spec/sqisign-20260901.pdf#page=23) のイデアル標本化や写像生成、
非零の鍵係数、商曲線の指数、ヒントの探索範囲内に候補が存在することは別途必要です。
商曲線に独立な $p+1$ ねじれの対を与えられる場合には `Key.quotient_exponent` でその指数条件を確認できます。

`Key.of_odd_degree` は、鍵係数がすでに超特異であると分かっている場合に、任意の奇数次数に対応します。
上の互いに素という制約を外し、輸送した 2 冪基底と合同式から点数を導きます。
さらに [商曲線上の倍算の周期](../Foundation/Isogeny/SQIsign/Period.lean)で元の曲線の指数を導きます。
まず基底が張る部分群の指数は $c^2$ なので、$Q=[2^f]P$ は $c^2$ 倍で零になります。
商曲線の指数条件と双対の座標関係から、$[2]Q$ が非零なら $b$ 回の倍算で符号を除き元に戻ります。
$c=3,27,17$ の順に $b=2,18,8$ を使うと、
$\gcd(c^2,2(2^b\pm 1))$ は両符号とも $c$ を割り切ります。従って $[c]Q=0$ です。
この経路でも商曲線の指数と探索候補は必要です。

## チャレンジと応答

- [Challenge](../Foundation/Isogeny/SQIsign/Challenge.lean) は位数 $2^{\lambda+2}$ の独立な基底に対し、
  $[4](P+[c]Q)$ の位数が $2^\lambda$ になることを示します。
  素数次数の商写像の局所仕様から合成写像の核を導き、異なるチャレンジが異なる核を与えると証明します。
  商曲線や j 不変量まで相異なるという主張は含みません。
- [Diamond](../Foundation/Isogeny/SQIsign/Diamond.lean) は可換な4辺の同種写像と各辺の双対から、
  署名側と検証側の積写像の両合成が $[q+d]$ であることを導きます。
- [Kernel](../Foundation/Isogeny/SQIsign/Kernel.lean) では $q+d=2^e$ と q の奇数性を使います。
  検証写像の核がコミットメント曲線の $2^e$ 捩れ点の像に一致することを Bézout の等式で証明します。
- [Basis](../Foundation/Isogeny/SQIsign/Basis.lean) と
  [Packaging](../Foundation/Isogeny/SQIsign/Packaging.lean) は列ごとの基底変換、逆変換、
  行列の同時符号反転、余分な2ビットからの4倍を扱います。
  復元した二つの点が生成する部分群と検証写像の核が、同時符号の選択を除き一致します。

[Matrix](../Foundation/Isogeny/SQIsign/Matrix.lean) は 2 冪剰余環で逆行列を計算します。
`Kani.invert` と `Kani.undo` は行列式が奇数なら左右両方の積が単位行列になり、
その位数で消える点に作用させても元に戻ることを証明します。
[Parity](../Foundation/Isogeny/SQIsign/Parity.lean) と `Kani.Packing.unit` により、
最後の層で2列が非零かつ異なることから行列式の奇数性も導きます。
元のコミットメント基底の独立性と二つの基底変換の等式が入力です。
`Kani.Packing.normalized` は Algorithm 3.9 の2回の基底変換で独立に符号が変わっても適用できます。

[基底変換](../Foundation/Isogeny/SQIsign/Change.lean)では、2 倍写像の核が高々 4 点であれば、
独立な基底から任意の同精度のねじれ点の対への行列が一意に存在すると証明しています。
`Kani.full` は $2^e$ で消える各点の 4 分点を、精度 $e+2$ の基底から構成します。
有限群全体での 4 倍写像の全射性は不要です。

[応答の存在](../Foundation/Isogeny/SQIsign/Response.lean)を示す `Kani.pack` は、3 組の独立な基底と
2 倍写像の核の上界から、二つの基底変換を同時に満たす行列の存在を導きます。
`Arithmetic.payload` は指定した可換図式、次数、ヒントの復元、積の分解などの条件の下で、
正規化を経てコミットメントを復元できるペイロードの存在を示します。
行列の計算手順と、実際の署名器が出力するすべての応答に対する条件は引き続き検証が必要です。
積の因子を比較する幾何学側の全射性も別の条件です。

## 署名ゲームへの接続と残る仮定

[`SQIsign.Arithmetic.sign_correct`](../Foundation/Isogeny/SQIsign/Arithmetic.lean) は以下の条件から、
正直に生成した署名を任意の固定ハッシュで検証すると確率1で受理されることを導きます。

1. 公開鍵の基底と素数次数の商写像が、実際のチャレンジ曲線を表す。
2. `Generates` が成り立つ。すなわち応答生成の台にある各出力について、次数条件を満たす幾何学的な可換図式と
   変更前後の基底の関係が得られる。
3. `Splitting` が成り立つ。すなわち指定した積写像の核を与える入力から、2次元同種写像計算が
   正しい第一因子を選び、同時符号反転にも整合する。

四元数イデアルのサンプラー、Deuring 対応、種数2の分解アルゴリズムを実装から検証する作業が残ります。
この正当性証明から特殊健全性や OneEnd の計算困難性は導けません。

## 積の商写像と因子の順序

[仕様の Algorithm 4.133](https://sqisign.org/spec/sqisign-20260901.pdf) に対し、
`Arithmetic.verify_chain` は上の `Splitting` を次の局所条件に分解してバイト列での検証までつなぎます。

1. [Tower](../Foundation/Isogeny/SQIsign/Tower.lean) では、各段が全射で、現在の生成元の
   最後の 2 ねじれの層を核とすることから、全段を合成した写像の核と全射性を導きます。
   `Diamond.onto` は幾何学的な点が 2 で割れることと双対の恒等式を使います。
   この二つの全射の核は一致するため、可換な比較同型が一意に存在します。
2. [Factors](../Foundation/Isogeny/SQIsign/Factors.lean) では、比較同型の逆の第1列が双対写像の次数等式を満たすとき、
   `Polarized.row` が第1行の次数和 1 と次数 1 の成分の単射性を導きます。第1成分が零なら、実際の第1射影の制限の
   核の大きさは補次数 d に一致します。これは実行結果の次数が全次数の半分未満という条件と矛盾します。
   よって第1成分の次数は 1 で、正規化された曲線係数が一致します。
3. `Backend.splitting` により上の二つの結果を結合します。具体的なテータ座標での各段の実装、
   短い因子を先に置く規約、比較同型の偏極と座標の正規化は幾何学側の証明義務です。
   両方が4.126で正規化済みなら、[Theta.canonical](../Foundation/Isogeny/SQIsign/Selection.lean) により
   次数1での j 不変量の一致から曲線係数の一致が従います。
