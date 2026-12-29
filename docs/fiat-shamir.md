# Fiat–Shamir with Hints を使う

`import Foundation.FiatShamir` で古典的なランダムオラクルモデル（ROM）の証明を使えます。
固定したパラメータでは `FiatShamir.Sigma.bound`、パラメータ族では `FiatShamir.secure` が入口です。
[実行可能な Lean の証明例](../Foundation/Examples/Signature/FiatShamir.lean) は、
小さな方式でヒント付きシミュレーションと署名ゲームの判定を検査します。

## プロトコルを与える

1. [`Sigma`](../Foundation/FiatShamir/Sigma.lean) に関係、鍵生成、コミットメント、応答、検証を与えます。
   鍵生成が関係を満たすことを `valid` で示します。秘密状態は応答の計算にだけ使います。
   完全性 `Complete` を示すと、任意の固定ハッシュ関数での署名の正しさを `sign_correct` から得られます。
2. `SpecialSoundness R` に、同じコミットメントで異なるチャレンジに受理された二つの応答から
   関係 `R` の証人を返す関数と正しさの証明を与えます。公開文の分布は鍵生成と共有し、証人型は変更できます。
3. ヒントの分布 `hint x` とシミュレータ `sim x h` を固定します。
   `HintWHVZK` では一つの公開文に対して独立なヒントを毎回引きます。
   識別器が見るのは公開文と対話記録の列です。実験全体で鍵は一度だけ生成します。
   各鍵で一回分の分布が等しければ `simulated_eq` で任意の長さの列の等しさを得られます。
   通常の `WHVZK` は単位型のヒントを使い、`WHVZK.withHints` で任意のヒント分布に移せます。

## 有限の上界を使う

[署名ゲーム](../Foundation/FiatShamir/Game.lean) の `Forger` は `hash`、`sign`、`draw`、
`submit` を使います。単一鍵の下でハッシュの入力はコミットメントとメッセージの組です。
署名はコミットメントと応答の組で、検証時にチャレンジを再計算します。
一度でも署名を要求したメッセージへの提出は、別の署名を添えても失敗します。
署名者、攻撃者、最終検証が一つの表を共有します。入力集合が有限なら `game_eager` で
関数を最初に一度選ぶゲームに書き換えられます。`ROM.eagerStep` は後続の実験を含む
Polygraph の等式変形を与えます。

| 記号 | Lean で示す条件 |
|---|---|
| h, q | `Bounded` による各経路のハッシュ要求数と署名要求数の上限 |
| δ | `Spread` による鍵ごとのコミットメントの最大点確率の上限 |
| ε | `observer` が q 件の実対話と模擬対話を識別する確率差の上限 |
| η² | `solver` のヒント付き関係に対する成功確率と、チャレンジ数の逆数の和の上限 |

[`Sigma.bound`](../Foundation/FiatShamir/Soundness.lean) はこのとき次の不等式を与えます。

$$
\Pr[\mathrm{EUF\text{-}CMA}] \le (h+1)(\varepsilon+\eta) + q(h+q)\delta.
$$

- [`programming`](../Foundation/FiatShamir/Programming.lean) は、署名に使う入力が表にあると
  シミュレーションを中止し、全署名要求にわたる損失を抑えます。
- [`slots`](../Foundation/FiatShamir/Passive.lean) は最終検証も一つの候補に含めます。
  [`withHints`](../Foundation/FiatShamir/Reduction.lean) は対話記録の列を一括で置き換えます。
- `hinted_sq` は第一段階の出力を共有して、独立な二回の試行に特殊健全性を適用します。
  二乗に対する Jensen の不等式で、第一段階を平均した成功確率の二乗を抑えます。

## 漸近的安全性を使う

[`secure`](../Foundation/FiatShamir/Security.lean) は、δ とチャレンジ数の逆数が無視可能で、
ヒント付き wHVZK と `HardWithHints` が成立するとき、
許容した攻撃者クラスに対する `SecureOnWithin eufCma` を導きます。
`closed` では多項式の問い合わせ上限と、構成した識別器・証人探索器が各クラスに属することを示します。
問い合わせ数だけでは私的計算の時間は制限されません。PPT として適用する場合は、
対象の計算モデルで効率性と帰着の閉性を別途示してください。

定義と帰着は [A Complete Security Proof of SQIsign 第3節](https://eprint.iacr.org/2025/379)
を参照しています。ここでの上界は上記のゲームについて Lean で導いたものです。
対象は古典 ROM の通常の EUF-CMA です。量子問い合わせ、強い偽造不能性、
SQIsign 固有の鍵・署名表現や数学的仮定の具体化はこの定理の対象外です。
