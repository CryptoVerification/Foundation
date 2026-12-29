# IND-CCA2 を証明する

`import Foundation.CHK` で、適応的選択暗号文攻撃に対する公開鍵暗号の安全性を扱えます。
中心となる [`CHK.advantage_le`](../Foundation/CHK/Security.lean) は、任意の攻撃者
`A` に対して二つの帰着先を具体的に構成し、次の不等式を証明します。

$$
\operatorname{Adv}^{\mathrm{IND\text{-}CCA2}}_{\mathrm{CHK}(S,I)}(A)
\le
\operatorname{Adv}^{\mathrm{sID\text{-}CPA}}_I(B)
+ \Pr[\mathrm{SUF\text{-}1CMA}_S(F) = 1].
$$

`B = CHK.toIBE S I A` は ID ベース暗号の攻撃者で、`F = CHK.toOneTime S I A` は
一回限りの署名の攻撃者です。二つのゲームの上界が分かれば、次の形で使えます。

```lean
module

import Foundation.CHK

open Foundation.Probability
open scoped ENNReal

example (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)
    (A : INDCCA2Adversary (CHK.scheme S I)) (ε δ : ℝ≥0∞)
    (hi : I.advantage (CHK.toIBE S I A) ≤ ε)
    (hs : OneTime.successProb S (CHK.toOneTime S I A) ≤ δ) :
    INDCCA2.advantage (CHK.scheme S I) A ≤ ε + δ :=
  (CHK.advantage_le S I A).trans (add_le_add hi hs)
```

[使用例](../Foundation/Examples/PKE/CHK.lean) には、復号の正しさ、問い合わせの上限、
署名の判定条件、チャレンジを再送したときの署名ゲーム全体の結果もあります。

## 方式と二つの前提

[CHK 変換](../Foundation/CHK/Scheme.lean) は暗号化のたびに一回限りの署名鍵対を生成します。
検証鍵 `vk` を宛先 ID として平文を暗号化し、得られた内部暗号文 `c` に署名します。
送信する暗号文は `(vk, c, σ)` です。復号では署名を検証し、成功した場合に限り
マスター秘密鍵から `vk` 用の秘密鍵を抽出して `c` を復号します。

| 前提 | ゲームの規則 |
|---|---|
| [選択的 ID-CPA](../Foundation/Notions/IBE.lean) | 公開パラメータ生成前に対象 ID を決めます。前後の両段階で対象以外の ID の秘密鍵を適応的に取得できます。 |
| [強い一回限り署名](../Foundation/Notions/Signature/OneTime.lean) | 署名を一度も求めずに提出するか、一度だけ署名を求めてから提出します。署名を受け取った組と異なる有効な組が成功です。同じメッセージへの別の有効な署名も含みます。 |

型 `IBE S.PublicKey S.Message` が、IBE の宛先 ID と署名検証鍵、IBE 暗号文と署名対象の
型の一致を保証します。`CHK.correct` は両方式の正しさから合成方式の正しさを導きます。

[Canetti・Halevi・Katz の原論文](https://eprint.iacr.org/2003/182.pdf#page=9) と
[Boneh・Canetti・Halevi・Katz の論文の第 4 節、定理 1](https://www.cs.umd.edu/~jkatz/papers/id-cca-journal.pdf#page=10)
の署名を使う構成に基づいています。ここでは決定的な鍵抽出と復号を使い、乱択は離散分布で表します。
平文の長さに制約がある方式では、同じ長さの平文を一つの型にまとめてください。

## 適応的な復号問い合わせ

[`INDCCA2.experiment`](../Foundation/Notions/PKE/INDCCA2/Goal.lean) は、最初の段階で
公開鍵を渡し、復号を許可します。攻撃者が二つの平文と状態を返すと、公平なビットに従って
片方を暗号化します。次の段階ではチャレンジ暗号文と等しい問い合わせに `none` を返し、
それ以外を通常どおり復号します。攻撃者は最後にビットを推測します。

各段階を [`Query`](../Foundation/Probability/Query.lean) の木で記述します。
`Query.request ct` の応答を見て次の要求を選べます。`Query.sample law` は手元での乱択です。
復号関数を受け取るのはゲームだけです。第一段階で準備した要求を状態に保存しても、
第二段階で実行するとチャレンジの制限を受けます。`INDCCA2.guess_congr` は、
チャレンジ以外の復号結果が一致する限り、第二段階全体の結果の分布が一致することを示します。

[両段階を使う例](../Foundation/Examples/PKE/INDCCA2.lean) では、前に 1 回、後に 2 回
問い合わせます。拒否された要求も 1 回と数えます。既存の公平なコインを使うプログラムには
[`CryptoOracle.Program.toQuery`](../Foundation/Oracle/Query/Stateless.lean) を使えます。

## 成功確率の差をどう抑えるか

[実ゲームとシミュレーション](../Foundation/CHK/Games.lean) で、署名鍵の生成を冒頭にそろえます。
対象の検証鍵を持つ暗号文を両段階で拒否すれば、対象 ID の秘密鍵を使わずに応答できます。
ほかの検証鍵への復号要求は最大 1 回の秘密鍵抽出で処理できます。

| 対象の検証鍵を持つ問い合わせ | 実ゲームとシミュレーションの比較 |
|---|---|
| 無効な署名 | 両方が拒否します。 |
| チャレンジ前の有効な署名 | 署名を要求せずに一回限り署名のゲームに提出できます。 |
| チャレンジそのものの再送 | 両方が拒否し、署名の成功確率にも加算しません。 |
| チャレンジ後の別の有効な組 | 署名を 1 回要求して得た組と異なるため、強い一回限り署名のゲームで成功します。 |

[`Query.gap_le_monitor`](../Foundation/Probability/Query/Monitor.lean) が最初の該当要求を
記録します。[署名への帰着](../Foundation/CHK/Signature.lean) はその組をそのまま提出します。
どちらの段階で見つかるかを事前に当てる必要がないため、偽造成功確率を一度だけ足します。

## 圏論的な特徴付けと IND-CPA への含意

[`INDCCA2.channel S A`](../Foundation/Notions/PKE/INDCCA2/Channel.lean) はチャレンジビットから
最終回答への確率核です。優位性は正答確率と 1/2 の差の絶対値です。

| 定理 | 結論 |
|---|---|
| `INDCCA2.two_mul_advantage` | 二つの世界で `true` と答える確率の差の絶対値は優位性の 2 倍です。 |
| `INDCCA2.advantage_eq_zero_iff` | 固定した攻撃者の優位性が 0 であることと、確率核が入力を捨てる射を経由して分解できることが同値です。 |
| `INDCCA2.zero_queries_iff` | 復号要求が両段階とも 0 回の場合の上界と、同じ方式の IND-CPA の上界が同値です。 |
| `INDCCA2.cpa_of_cca2` | 方式族と数値上界を変えずに IND-CCA2 から IND-CPA を導けます。 |

[両実験の分布の一致](../Foundation/Notions/PKE/INDCCA2/FromINDCPA.lean) を直接証明しています。
[`INDCCA2.cpaArrow`](../Foundation/Crypto/Semantics/Security/INDCCA2.lean) は、安全性問題の圏で
CPA から CCA2 へ向かう射です。安全性の述語はこの射に沿って逆向きに引き戻されます。
`cpa_secure` と `cpa_bounded` が対象とする CPA 攻撃者は、復号を使わずに埋め込んだときに
指定した CCA2 攻撃者クラスに属するものです。

## 計算資源と証明の範囲

[`CHK.boundedOn` と `CHK.secure`](../Foundation/CHK/Family.lean) は、同じ二つの変換に沿って
数値上界と無視可能性をそれぞれ引き戻します。`CHK.Preserves` に必要なのは、
変換後の攻撃者がそれぞれの許容クラスに属するという証明です。
`CHK.Preserves.withQueries` で、既存の条件に前後別の問い合わせ回数制約を追加できます。

`CHK.toIBE_bounded` は問い合わせ回数を扱います。ローカル計算も含めて時間を数える場合は
[一様多項式時間の証明](chk-ppt.md) を使えます。共有セルを使う機械について
`CHK.PPT.Suite.preserves` が両帰着のクラス保存を証明します。基本操作の実装証明と
両方式の安全性があれば、`Suite.secure_code` を有限プログラムに直接適用できます。
