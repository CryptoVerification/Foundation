# SQIsign v3.0 の証明範囲

`import Foundation.SQIsign` で、圧縮署名のゲームと古典 ROM・量子 ROM での条件付き安全性定理を利用できます。
対象は [公式仕様 v3.0](https://sqisign.org/spec/sqisign-20260901.pdf) のアルゴリズム 3.10、3.22〜3.24 と、
[第8.1節](https://sqisign.org/spec/sqisign-20260901.pdf#page=104) の図4の Hsim、問題 8.1.4 の経路です。
Hunif を使う定理 8.1.7 の数値評価は含みません。

`import Foundation.Isogeny.SQIsign` で [算術の検証](sqisign-arithmetic.md) と
[公開鍵と署名のバイト表現](sqisign-wire.md) を追加できます。
`Field.representation` は二次拡大体の係数から特異曲線と超特異性の条件を満たさない曲線を除きます。
`Arithmetic.bytes_correct` は幾何学的な分解と応答の生成条件から、バイト列を経由した受理確率 1 を導きます。

`Arithmetic.verify_bytes` はハッシュ関数の入力を含め、任意の固定バイト列オラクルに対する正当性を示します。

[四元数整環から署名分布・量子安全性までの証明範囲](sqisign-foundations.md) に、
各定理で必要な幾何学と分布の仮定をまとめています。

## どの結果を使うか

| 目的 | Lean での入口 | 内容 |
|---|---|---|
| 開始曲線の群構造 | `Base.LI.group`、`Base.LIII.group`、`Base.LV.group` | 全有理点の群同型と正確な指数 |
| 鍵とチャレンジ | `Key.generate` | 次数と群の条件、探索候補から公開鍵復元と秘密側との核の一致 |
| 応答行列の存在 | `Arithmetic.payload` | 基底、可換図式と分解条件から復元に成功する行列の存在 |
| 署名の正しさ | `Suite.sign_correct` | 鍵生成と応答の台で正しく復元できれば、任意の固定ハッシュで受理 |
| 圧縮署名を一般定理につなぐ | `Suite.game_eq` | 署名履歴を共有し、成功確率を含む結果分布が一致 |
| 有限の上界 | `Geometry.bound` | ハッシュ・署名の要求数と各誤差を分けて評価 |
| 古典的な漸近的安全性 | `SQIsign.secure` | 任意の許容クラスについて帰着の閉性を要求 |
| 有限命令プログラム | `SQIsign.PPT.secure` | 署名攻撃者、識別器、証人探索器に共通の機械モデルを適用 |
| 量子問い合わせを含むゲーム | `Suite.quantumWin` | 有限のレジスタと古典的な署名要求 |
| 帰着プログラムの生成 | `Reduction.Compiler.closed` | 各部品の仕様から2本のプログラムの計算量と分布誤差を導出 |
| 量子の有限上界 | `Suite.quantum_bound` | 分岐ごとに最大 q 回の重ね合わせ問い合わせを許す |
| 量子の漸近的安全性 | `SQIsign.quantum_secure` | 許容クラスに対する署名アクセス付き識別仮定を使用 |
| 量子ハッシュ問い合わせなし | `Suite.no_query`、`SQIsign.signing_only` | 適応的な署名要求があっても成功確率は 2⁻ˡ 以下 |
| 古典ゲームとの整合性 | `Suite.classical_eq` | 古典攻撃者を埋め込んだ場合の成功確率が一致 |

[Lean の例](../Foundation/Examples/Signature/SQIsign.lean) では、署名を要求してそのまま再提出する
有限命令プログラムを記述し、全署名応答について命令列とゲームの対応を確認します。
この例の成功確率は古典ゲームでも量子ゲームへの埋め込みでも 0 です。

[追加の算術検証](sqisign-arithmetic.md) では、公開法の素数性、開始曲線、チャレンジの核、
Kani の可換図式と基底変換から `Suite.Correct` を得るための条件を扱います。

## 署名形式と曲線

[Protocol](../Foundation/SQIsign/Protocol.lean) にレベル I、III、V の素数パラメータ、応答指数、
チャレンジ長を収録しました。署名はチャレンジ、補助曲線、行列、二つの基底ヒントからなります。
行列の各成分は応答指数に 2 を加えたビット幅です。正規化は法を取った全成分の同時符号反転と
元の行列を辞書順で比較します。[Game](../Foundation/SQIsign/Game.lean) は署名者のコミットメントを
攻撃者へ渡さず、最終検証時に復元した曲線を使います。復元失敗時には拒否します。
ハッシュは一つの公開鍵に固定した関数 HASH(pk, Ecom, msg) をモデル化します。

[Curve](../Foundation/SQIsign/Curve.lean) では標数 p、要素数 p² の体上のモンゴメリ曲線を使い、
判別式が 16(A² − 4) になることと非特異性を示します。超特異性は
[フロベニウス跡の判定条件](https://math.mit.edu/classes/18.783/2022/LectureSlides13.pdf#page=4)
を用います。有限アフィン点の個数が p で割り切れるという要件から、無限遠点を含む跡の整除性を導きます。
この要件は曲線を供給する側で証明します。

## 数学的仮定と誤差

[Hints](../Foundation/SQIsign/Hints.lean) の `Geometry.OneEnd` は、公開曲線上で効率よく表現できる
次数 p⁴ 以下の非スカラー自己準同型を要求します。Hsim は一様チャレンジ、定常分布の曲線、
条件付きで一様な奇数次数の同種写像、補次数の巡回同種写像を順に使います。
最初の候補集合が空のときはチャレンジと曲線を保持して失敗を返します。成功時の次数と始域・終域の
条件は `Geometry.hsim_valid` で確認します。これらの証明用ヒントと署名に含まれる基底ヒントは別の型です。

ハッシュ要求を h 回、署名要求を q 回まで許すとき、[Bounds](../Foundation/SQIsign/Bounds.lean) の上界は

$$
\Pr[\mathrm{EUF\text{-}CMA}] \le (h+1)(\beta+q\delta+\eta) + q(h+q)(\rho+\delta).
$$

- ρ は定常分布の最大点確率の上限、δ は実際のコミットメント分布と定常分布の統計距離の上限です。
  [Mixing](../Foundation/SQIsign/Mixing.lean) で一括観測に対する qδ と、鍵ごとの点確率上限 ρ+δ を証明します。
- β は実際のコミットメント分布を使った段階で残るシミュレーションの識別優位性の上限です。
- η² は Hsim 付き OneEnd の成功確率とチャレンジ一致確率 2⁻ˡ の和の上限です。ここで l はチャレンジ長です。
  パラメータ n 以上の長さが最終的に確保されれば、一致確率の無視可能性は `challenge_negligible` から従います。

## 定常分布を使った署名の上界

[Distribution](../Foundation/Isogeny/SQIsign/Distribution.lean) は
[Fiat–Shamir with Hints の論文の命題2.4](https://opencryptology.org/2025/379/versions/20250319T034903Z.pdf#page=9)
の評価を、[SQIsign 仕様の第4.7節と第8.1節](https://sqisign.org/spec/sqisign-20260901.pdf) に使う部分を扱います。
署名のバイト列、別の鍵や不正な入力を含む任意のバイト列へのハッシュ要求を許します。

| 証明した内容 | 定理 |
|---|---|
| 一つの曲線係数の定常確率は同じ j 不変量の全体の確率以下 | `WalkLaw.point` |
| 次数 $D \ge p\,2^{2\lambda}$、$4D\delta^2\le p$ から $\delta\le 2^{-(\lambda+1)}$ | `WalkLaw.error_le` |
| 共通の代表選択を通しても統計距離の上界が保たれる | `WalkLaw.close` |
| 最大点確率の上界をチャレンジ一致確率の12倍で抑える | `Parameters.Valid.light` |
| 実際の署名バイト列ゲームの有限上界、漸近的 EUF-CMA | `Wire.walk_bound`、`Wire.walk_secure` |

`WalkLaw` では j 不変量ごとの定常確率 $24/((p-1)|\mathrm{Aut}(E)|)$、
自己同型が少なくとも二つあること、グラフ上の1歩の混合評価、実コミットメントとの分布対応を仮定します。
点ごとの上界は $12/(p-1)$ となります。混合誤差の上界はレベル I、III、V の順に
$2^{-129},2^{-193},2^{-257}$ です。これらは偽造確率を評価する式の一部です。
特殊健全性、シミュレーションの識別優位性、ヒント付き OneEnd の仮定が別途必要です。
論文のグラフのスペクトル評価や、イデアルを生成する実装の分布自体は今回の証明に含みません。

## 古典の帰着プログラム

[Machine](../Foundation/SQIsign/Machine.lean) は `CHK.PPT.Code` の固定命令列を使います。
`Encoding.Implements` は各コインの両結果とすべての正しい応答で実行との対応を要求します。
不正な要求を出す機械はこのクラスに入りません。`Encoding.bounded` は命令列の静的時計から
二種類の問い合わせ上限を導きます。[PPT](../Foundation/SQIsign/PPT.lean) では、識別器と証人探索器の
実装が外部オラクルに依存せず、出力分布が無視可能な誤差内に収まることを要求します。
[帰着のコード](../Foundation/SQIsign/Reduction/Compiler.lean) は位置の選択と実行状態の保存を一度だけ行います。
識別器はその状態から一度再開して検証します。証人探索器はヒントを一件ずつ処理し、
同じ保存状態から独立な乱数で二度再開します。中断を含む出力分布を一般定理と照合しています。

`Reduction.Compiler.closed` は、機械の各部品についての
[局所仕様](../Foundation/SQIsign/Reduction/Correctness.lean) から両帰着の閉性を証明します。
ソースの時計が t、各部品の誤差が ε のとき、初期化・反復・終了を合わせた一段階の誤差上限は
(t+2)ε です。入力のヒント列は逆順のスタックに格納し、出力の順序を保ちます。
`SQIsign.PPT.secure` の利用者が用意するのは、符号化、位置とチャレンジのサンプラー、
ヒント一件のシミュレータ、中断・再開の各ステップと不変条件、検証と二応答の演算です。

## 量子ランダムオラクル

[`Foundation.QROM`](../Foundation/QROM) は複素振幅のレジスタに対し、同じ関数を応答レジスタへ
XOR する線形可逆ゲートを定義します。部分測定では各分岐を再正規化せず、確率質量の和を保ちます。
[Quantum](../Foundation/SQIsign/Quantum.lean) は、一度選んだハッシュ関数を量子問い合わせ、署名、検証で共有します。
古典攻撃者の埋め込みは、一回の量子問い合わせ、測定、レジスタの復元を使います。

[量子帰着](../Foundation/QROM/Identification.lean) は
[Measure-and-Reprogram 2.0](https://eprint.iacr.org/2020/282.pdf#page=6) の手法を使い、
各問い合わせの前後と最終出力を合わせた 2q+1 個の候補から一様に選びます。
測定したアドレスに対して独立なチャレンジを出し、その一点でハッシュを更新します。
署名者は元のハッシュを使います。対象メッセージを署名した経路は鮮度条件で必ず負けるので、
他のメッセージへの応答だけが成功確率に影響します。

`Suite.quantum_bound` が証明する有限上界は次の通りです。

$$
\Pr[\mathrm{EUF\text{-}CMA}] \le (2q+1)^2 \Pr[\mathrm{identificationWin}].
$$

右辺のゲームでは、チャレンジの前に固定した曲線とメッセージを復元し、チャレンジが一致する
署名だけを受理します。任意の有限レジスタのゲート、部分測定、古典乱数、適応的な古典署名要求を
扱います。[漸近定理](../Foundation/SQIsign/QuantumSecurity.lean) は q が多項式で、
選んだ攻撃者クラスでこの識別成功確率が無視可能という追加仮定を使います。
q=0 の場合は [チャレンジの推測確率](../Foundation/SQIsign/NoQuery.lean) から直接上界を得ます。

[Aardal らの論文要旨](https://opencryptology.org/2026/3614) はチャレンジ分布と受理条件を
変更した方式を扱っています。このライブラリの v3.0 モデルにはその結果を仮定していません。

## 残る証明義務

1. 実際の曲線・イデアル・同種写像演算を `Suite` と `Geometry` に与え、鍵生成、チャレンジ商、
   応答生成、Kani 計算、正しい復元、列挙した同種写像の完全性を証明する。
2. 同じコミットメントを復元する二つの異なる応答からの特殊健全性 `TwoOpenings`、
   グラフの評価と実際の分布との対応、実コミットメントでの秘匿性を証明する。ヒント付き OneEnd の困難性は暗号学的仮定として残る。
3. 実際の符号化・乱数生成・ハッシュ実装と理想化したゲームの対応を示し、上記の各部品を具体化する。
4. 量子識別仮定をより基礎的な仮定から導き、一様な量子回路のゲート計算量を検証する。

固定された三つのパラメータの採用だけでは漸近的安全性や各レベルの具体的なビット安全性は導けない。
