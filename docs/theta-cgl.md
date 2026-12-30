# Theta-CGL の検証範囲

`import Foundation.Isogeny.ThetaCGL` は
[Kunzweiler らの論文の Algorithm 1](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/articles/thetaCGL.pdf#page=14)
と [Algorithm 8](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/articles/thetaCGL.pdf#page=25)
のうち、次元 1、次数 2 と 4 の方式を扱います。高次元版や次数 8 の公式は対象外です。

## 使い方

```lean
import Foundation.Isogeny.ThetaCGL

open ThetaCGL ThetaCGL.Example

example (m : List Bool) : (run sqrt initial m).1 ≠ 0 :=
  parameters.denominator valid m

example (m : List Bool) :
    Legal (start initial) (kernels sqrt initial 1 m) :=
  parameters.legal valid m

example {m n : List Bool} (h : hash sqrt initial m = hash sqrt initial n)
    (w : Exact.walk sqrt initial 1 m = Exact.walk sqrt initial 1 n) : m = n :=
  Exact.separate parameters valid h w

example (m : List Quartic.Block) :
    hash (Quartic.square fourth) initial (Quartic.translate fourth imag initial 1 m) =
      Quartic.hash fourth imag initial m :=
  comparison m
```

[Example](../Foundation/Isogeny/ThetaCGL/Example.lean) では $\mathbb F_7[i]/(i^2+1)$ の 49 元を
列挙し、正しい平方根を選択できることまで証明しました。トレース条件を満たす Legendre パラメータを
$-1,2,4$ に分類することで、任意長の入力について被開平数が平方元であることを示します。
初期値は $(1:2)$ です。この小さな体は算術検証専用です。

## 1 ビットの処理

[Point](../Foundation/Isogeny/ThetaCGL/Point.lean) の `step` は、現在の座標 $(a:b)$ から
$u=a^2+b^2$、$v=a^2-b^2$ を計算します。ビットで $r=\pm\sqrt{uv}$ の符号を決め、
$(u+r:u-r)$ に進みます。正規化はメッセージの処理が終わってから一度だけ行います。

- `Regular.next` は四つの値 $a,b,u,v$ の非零性を保存します。
  `Parameters.denominator` は最終出力の分母が消えないことを示します。
- 正規化した比を $z=b/a$ とし、$\lambda(z)=(2z/(1+z^2))^2$ と置きます。
  次の比 $w$ はどちらの符号でも $\lambda(w)=z^4$ を満たします。
- [Legendre](../Foundation/Isogeny/ThetaCGL/Legendre.lean) の `Parameters.quotient` は、
  $y^2=x(x-s)(x-s\lambda(z))$ の $x=s$ を核とする商の係数が、次の比 $w$ と
  $s'=s(2/(1+z^2))^2$ から求めた係数と一致することを示します。
  [CGL の点数保存定理](cgl.md) により各商でもトレース条件が保たれます。

## 2 ビットごとに四乗根を一度使う方式

[Algorithm 5](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/articles/thetaCGL.pdf#page=21)
の方式は、$r^4=uv$ を満たす四乗根を入力 2 ビットで選び、$(a+r:a-r)$ に進みます。
[FourthRoot](../Foundation/Isogeny/ThetaCGL/FourthRoot.lean) の `branch_injective` は、
符号反転と原始 4 乗根の乗算による 4 通りの選択が相異なることを示します。

[Quartic](../Foundation/Isogeny/ThetaCGL/Quartic.lean) の `Quartic.Parameters.pair` は、
適切な符号を選んで次数 2 の処理を 2 回行うと、結果が非零定数倍を除いて一致することを示します。
`Quartic.translate` は反復中に二つの計算の倍率を追跡します。平方根や四乗根の実装に対し、
入力座標の定数倍で符号の規約が保たれるという仮定は不要です。全反復での符号列の単射性と、
最後に正規化したハッシュの一致は `Quartic.Parameters.injective` と
`Quartic.Parameters.refinement` で確認できます。
[QuarticExample](../Foundation/Isogeny/ThetaCGL/QuarticExample.lean) は 49 元の体上で、
有効な全被開平数に対する四乗根の選択まで検証します。

## 衝突耐性の帰着

[論文の第3.5節と補題11](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/articles/thetaCGL.pdf#page=20)
が指摘するように、同じ段階で選んだ二つの符号は、直後の Legendre 係数に同じ値を与えます。
その後に使う核の座標には差が現れます。そこで、正規化した最終点と現在のスケールから
決まる 2 回の商を証明用の歩道に追加します。ハッシュの出力と入力長は変えません。

[Walk](../Foundation/Isogeny/ThetaCGL/Walk.lean) の `Parameters.injective` は、
$n$ ビットから $n+2$ 個の核座標への写像が単射であることを示します。
`Parameters.legal` は各座標が現在の方程式の非零の根であり、直前の双対核を使わないことを保証します。
`Parameters.endpoint` により出力が一致すれば追加の商を含む終点の j 不変量も一致します。

[Security](../Foundation/Isogeny/ThetaCGL/Security.lean) には次の二つの上界があります。

| 定理 | 衝突確率の上界 |
|---|---|
| `probability` | 同じ初期方程式から非後戻りで同一の終点に至る二つの異なる核座標列を得る確率 |
| `standard_bound` | [CGL](cgl.md) の通常の有向辺列に対する成功確率と、いずれかの歩道が例外的な始点を使う確率の和 |

`secure` は核座標列の問題 `TwoWalks` を用いる条件付き定理です。許容する計算量クラスで
この問題の成功確率が無視可能であることと、公開の順方向評価がそのクラスに収まることが仮定です。
始点は公開入力として与えます。実用パラメータでの初期値生成や平方根計算の計算量は別途必要です。
例外項の無視可能性や、論文中の自己準同型に関する仮定との同値性は主張しません。

[QuarticSecurity](../Foundation/Isogeny/ThetaCGL/QuarticSecurity.lean) では、長さ $2n$ の
ビット列を下位から 2 ビットずつ読みます。`Quartic.equivalent` は次数 4 の実際の計算に対する
衝突事象が変換後の次数 2 の衝突事象と一致することを示します。`Quartic.probability` と
`Quartic.secure` は $2n+2$ 歩の同じ核座標列の問題に確率損失なく帰着します。

## 入力の長さと同じ歩数での帰着

[Exact](../Foundation/Isogeny/ThetaCGL/Exact.lean) では、末尾の 2 回の商を除いた
$n$ 歩だけでも、出力が同じで入力が異なるときに必ず二つの歩道が異なることを証明します。
空列と 1 ビットの場合も含みます。

鍵となる `Regular.back` は、1 歩前の比を $z$、現在の比を $w$ とすると
$2w/(1+w^2)=z^2$ が成り立つことを示します。したがって最終出力 $w$ と
最後に通った核の座標 $s$ から、次のスケール $s(2/(1+z^2))^2$ が一意に定まります。
もう一つ先のスケールも $w$ から決まります。`Exact.extension` はこの復元が
先の $n+2$ 歩の核座標列と一致することを示し、`Exact.separate` は歩道と出力が両方一致すれば
入力が一致すると結論します。また `Exact.endpoint` により $n$ 歩後の曲線の
$j$ 不変量がハッシュ出力だけで決まるので、終点の一致も保たれます。

- `Exact.probability` と `Exact.secure` は $n$ ビットを $n$ 歩に帰着します。
- `Exact.standard_bound` はその $n$ 歩で通った始点だけを例外項の対象にします。
- `Quartic.Exact.probability` と `Quartic.Exact.secure` は次数 4 の $n$ ブロックを
  $2n$ 歩に帰着します。

対応する歩数での `TwoWalks` に関する仮定と、公開評価の計算量クラスに関する仮定を使います。

## CGL の仮定を共有できる場合

[Splitting](../Foundation/Isogeny/ThetaCGL/Splitting.lean) では、3 個の根がすべて体上にある
有効な方程式で、非零の根による商が再び同じ体上で分解すると仮定します。
`Splitting.of_cgl` はこの条件を `CGL.Parameters` から導きます。

Legendre 係数を $u$、スケールを $s$ とします。最初の商の判別式は $16s^2(1-u)$ なので、
分解すれば $r^2=1-u$ となる $r$ があります。商の二つの非零根は $s(1\pm r)^2$ です。
このうち $s(1+r)^2$ でさらに商を取ると、判別式は $64s^2(1+r)^2r$ となり、
$r$ 自身も平方元と分かります。`Splitting.fourth` はこの議論で $1-u$ の四乗根の存在を示します。
最初の theta 遷移直後の $u=(b/a)^4$ に適用すると、$a^4-b^4$ の四乗根が得られます。

`of_splitting` と `Quartic.of_splitting` は公開の体の列挙を使って、
それぞれ次数 2 と 4 の算術条件を満たす関数を作ります。列挙は存在証明用です。
具体的な実装を使う場合は、その平方根・四乗根関数の正当性と計算量を別途示す必要があります。

さらに $p\equiv1\pmod{12}$ なら、[CGL の例外点排除](../Foundation/Isogeny/CGL/Exceptional.lean)により
`Exact.standard` と `Quartic.Exact.standard` から例外項を含まない上界が得られます。
`Exact.standard_secure` と `Quartic.Exact.standard_secure` は通常の `CGL.Diamond` が同じ歩数で無視可能との仮定と、
計算量クラスがこの公開評価で閉じることを使う条件付きの衝突耐性定理です。
