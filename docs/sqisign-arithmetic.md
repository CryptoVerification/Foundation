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
2. [Factors](../Foundation/Isogeny/SQIsign/Factors.lean) では、比較同型の第1行の次数和が
   主偏極により 1 になることなどを `Row` で仮定します。第1成分が零なら、実際の第1射影の制限の
   核の大きさは補次数 d に一致します。これは実行結果の次数が全次数の半分未満という条件と矛盾します。
   よって第1成分の次数は 1 で、正規化された曲線係数が一致します。
3. `Backend.splitting` により上の二つの結果を結合します。具体的なテータ座標での各段の実装、
   短い因子を先に置く規約、比較同型の偏極と座標の正規化は幾何学側の証明義務です。
   抽象群の同型や j 不変量の一致だけで係数の一致を仮定することはできません。
