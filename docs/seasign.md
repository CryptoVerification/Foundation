# SeaSign の証明範囲

`import Foundation.Isogeny.SeaSign` で
[De Feo・Galbraith の原論文 §3、図1](https://iacr.org/archive/eurocrypt2019/114760208/114760208.pdf#page=8)
の二値チャレンジによる基本方式を扱えます。CSIDH への接続では [§3.3](https://iacr.org/archive/eurocrypt2019/114760208/114760208.pdf#page=10)
に従い、公開鍵とコミットメントをモンゴメリ係数で表現しています。

| 内容 | Lean の定理 |
|---|---|
| 棄却後の応答分布、新しいハッシュ地点での受理確率 | `SeaSign.Shape.rejection`、`Shape.rate`、`Shape.lower` |
| 任意の固定ハッシュでの正当性 | `SeaSign.Suite.sign_correct` |
| 成功会話と失敗フラグの完全な分布一致 | `SeaSign.Suite.simulation`、`Suite.fresh_sign` |
| 棄却時のハッシュ記録を消す誤差の上界 | `SeaSign.erase`、`Suite.cost_le`、`Suite.programming` |
| 原論文 Problem 2 への古典 ROM 帰着 | `SeaSign.Suite.transfer`、`Suite.square`、`Suite.bound` |
| 適応的な署名試行を許す漸近的 EUF-CMA | `SeaSign.secure` |
| CSIDH-512 と 128 ラウンドでの有限上界 | `SeaSign.Level512.bound` |

## 棄却を含む署名ゲーム

秘密指数は各座標で $[-B,B]$ から独立一様に選びます。分解素数の個数を $n$、並列ラウンド数を
$t$ として、応答半径を $R=ntB$、一時指数の半径を $W=R+B$ とします。
[標本化](../Foundation/Isogeny/SeaSign/Sampling.lean) は各チャレンジビットが 1 なら秘密指数を引き、
0 なら一時指数をそのまま使います。どちらのビットでも、どこか一つでも応答が範囲外なら
試行全体を棄却します。各固定チャレンジで、受理される乱数と応答の全体は一対一に対応します。

新たに一様なチャレンジを得た試行の受理確率は
$((2R+1)/(2W+1))^{nt} ≥ \exp(-1) > 1/3$ です。成功時には応答とチャレンジから公開鍵だけで
会話の分布を再現できます。既に値が確定したハッシュ地点も含めた任意の履歴に対し、
この受理確率が毎回成り立つという仮定は使いません。

[ゲーム](../Foundation/Isogeny/SeaSign/Game.lean) は署名要求ごとに試行を一回実行し、
失敗も呼び出し側に伝えます。呼び出し側は再試行を選べます。成功した署名を受け取った
メッセージだけが最終提出から除外されます。失敗時にもハッシュ表の記録は残ります。
[帰着](../Foundation/Isogeny/SeaSign/Programming.lean) は棄却した会話を捨てる際に、
既存の表との衝突と、後続コードが棄却地点を再度訪れる場合の両方を評価します。
後続コードには新たな署名要求と最後の検証も含みます。

## 古典 ROM での安全性

公開ハッシュの要求を最大 $h$ 回、失敗を含めた署名試行を最大 $q$ 回とします。
帰着先は [Problem 2](https://iacr.org/archive/eurocrypt2019/114760208/114760208.pdf#page=11) に対応します。
実際の小さな指数箱から得た公開鍵を受け取り、基点からその公開鍵に作用するイデアル類を
返すゲームです。帰着先の成功確率を $p$、棄却前のコミットメントの最大点確率の上界を $δ$ とすると、
次を満たす任意の $η$ を使えます。

$$
p + 2^{-t} ≤ η^2, \qquad
\Pr[\mathrm{EUF\text{-}CMA}] ≤ (h+1)η + q(h+q)δ.
$$

[点確率の証明](../Foundation/Isogeny/SeaSign/Entropy.lean) は、先頭の素数イデアルの作用が
基点を動かせば、隣り合う二つの指数は同じ曲線へ到達できないことを使います。これを
ラウンドごとに適用すると $δ=((W+1)/(2W+1))^t$ で十分です。イデアル類分布の一様性や
混合速度の仮定は要りません。CSIDH-512 の場合には
[次数3のイデアルの非単項性](../Foundation/Isogeny/SeaSign/DegreeThree.lean) からこの非自明性を導きます。
$n=74, B=5, t=128$ では $R=47360, W=47365$、したがって $δ=(47366/94731)^{128}$ が使えます。

[具体化](../Foundation/Isogeny/SeaSign/Parameters.lean) は `CSIDH.Correspondence` を仮定し、
鍵生成、一時曲線、検証のそれぞれを同じ正負の CSIDH ステップに結びます。
係数とイデアル類の幾何学的対応、Problem 2 の困難性、漸近的定理で使う帰着の計算クラス所属は
前提として残ります。漸近的定理はラウンド数が最終的に安全性パラメータ以上の族を対象にします。
この有限上界から固定値でのビット安全性を認定することはできません。固定時間の再試行実装、
実装のバイト列検証、複数公開鍵版、量子 ROM はこの結果に含まれません。
