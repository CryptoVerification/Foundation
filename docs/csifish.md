# CSI-FiSh の証明範囲

`import Foundation.Isogeny.CSIFish` で、曲線を列挙する simple 版と
Merkle 根を送る版の両方を使えます。対象は
[Beullens・Kleinjung・Vercauteren の原論文 §5.2–5.3、図3](https://www.esat.kuleuven.be/cosic/publications/article-3102.pdf#page=13)
に基づく古典 ROM の EUF-CMA です。攻撃者は公開ハッシュと署名を適応的に要求でき、
過去に署名を要求したメッセージの提出はすべて拒否します。

| 確認したこと | Lean の定理 |
|---|---|
| 任意の固定ハッシュに対する正当性 | `CSIFish.Suite.sign_correct`、`CSIFish.Merkle.Config.sign_correct` |
| 応答の一意性、完全な正直検証者ゼロ知識 | `CSIFish.Suite.unique`、`CSIFish.Suite.simulation`、`CSIFish.Suite.batch` |
| 二つの異なるチャレンジに対する特殊健全性 | `CSIFish.Suite.opening_valid` |
| 送信される署名と一般の Fiat–Shamir ゲームの分布一致 | `CSIFish.Suite.game_eq` |
| simple 版の有限上界と漸近的安全性 | `CSIFish.Suite.bound`、`CSIFish.secure` |
| 認証パスの正当性と束縛性の帰着 | `CSIFish.Merkle.correct`、`CSIFish.Merkle.binding` |
| Merkle 版の有限上界と漸近的安全性 | `CSIFish.Merkle.Config.bound`、`CSIFish.Merkle.Config.secure` |
| CSIDH-512 の係数に対する条件付きの有限上界 | `CSIFish.Level512.bound` |

## 署名の処理と確率評価

[プロトコル](../Foundation/Isogeny/CSIFish/Protocol.lean) では、送信する公開曲線の個数を
$k=S-1$、並列ラウンド数を $t$、スカラー群の位数を $N$ とします。
秘密スカラーは独立一様です。各チャレンジの候補は基点、各公開曲線、その二次ツイストの
計 $2k+1$ 個で、基点に対応する符号は一通りだけです。公開鍵の重複も許します。
署名は応答とチャレンジの二つのベクトルです。検証者は署名と公開鍵から一時曲線を復元し、
メッセージと合わせてハッシュを再計算します。

[シミュレーション](../Foundation/Isogeny/CSIFish/Simulation.lean) は応答を一様に選んで
一時曲線を復元します。チャレンジを固定すると応答は一様乱数の平行移動なので、
公開鍵ごとに会話の分布が厳密に一致します。
[帰着](../Foundation/Isogeny/CSIFish/Security.lean) の相手は原論文 §5.2 の twisted MT-GAIP です。
新たに生成した公開曲線列を受け取り、異なる二つの符号付き添字と、その間の作用を表す
スカラーを返したときに成功とします。署名オラクルも補助ヒントも与えません。

攻撃者のハッシュと署名要求がそれぞれ各実行経路で $h,q$ 回以下で、
帰着先の成功確率が $p$ なら、次を満たす任意の $η$ を使えます。

$$
p + (2k+1)^{-t} ≤ η^2, \qquad
\Pr[\mathrm{EUF\text{-}CMA}] ≤ (h+1)η + q(h+q)N^{-t}.
$$

[認証パス](../Foundation/Isogeny/CSIFish/Authentication.lean) では葉数を $2^d$ に固定し、
節の位置と種類をハッシュ入力に含めます。負の添字では元の葉を認証してからツイストします。
基点にはパスを付けません。各ラウンドに対応する開示を持ち、パスの重複はまとめません。
[ゲーム比較](../Foundation/Isogeny/CSIFish/MerkleSecurity.lean) では、公開された独立の種を使う
木用ハッシュの衝突確率を一回分だけ上式に加算します。木のハッシュの単射性は仮定しません。
この衝突ゲームの参加者が受け取る入力は種のみです。署名鍵と署名用のランダムオラクルを
内部で標本化する過程も含めて証明しました。

## 数学的な入力と限界

[CSIDH-512 との接続](../Foundation/Isogeny/CSIFish/Parameters.lean) は、同じ素数の証明、
非特異かつアフィン点が $p$ 個のモンゴメリ係数、実際の二次整環のイデアル類を使います。
スカラーは [公表された類数の因数表示](https://cosicdatabase.esat.kuleuven.be/backend/publications/files/conferencepaper/3124#page=8)
を法とする `ZMod N` です。$2^{257}<N<2^{258}$ と奇数性は Lean で確認しています。
`Level512.Certificate` には、曲線上のイデアル類の作用に加えて、次数3のイデアル類の
位数が $N$ であること、基点での自由性、次数3の一段の作用とツイストの対応を与えます。
[任意の指数への拡張](../Foundation/Isogeny/CSIFish/Cyclic.lean) はこれらから導きました。
[CSIDH の幾何学的対応からの導出](../Foundation/Isogeny/CSIFish/Montgomery.lean) では
`CSIDH.Correspondence` から自由性とツイストの法則を導き、位数の証明を追加すると
`Level512.certificate` が得られます。`CSIFish.coefficient` はスカラーを表す任意の指数ベクトルで
核の公式を反復した結果が同じ係数になることを示します。
類数計算自体、幾何学的対応の構成、短い代表元の生成器は未検証です。

漸近的定理は二つの標本空間の大きさが最終的に $2^n$ 以上になる族について、
多項式の問い合わせ上限、対象とする計算クラスでの困難性、構成された帰着のクラス所属を要求します。
Merkle 版では独立の木用ハッシュに対する衝突困難性と帰着の所属も必要です。
固定したパラメータのビット安全性、バイト列の解析、実装の乱数展開や SHAKE、量子攻撃者、
および既署名メッセージ上の別署名も対象とする強い偽造不可能性はこの定理の範囲外です。
