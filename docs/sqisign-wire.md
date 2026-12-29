# SQIsign v3.0 の公開鍵と署名のバイト表現

`import Foundation.Isogeny.SQIsign.Wire` で [公式仕様第6章](https://sqisign.org/spec/sqisign-20260901.pdf#page=98)
の公開鍵と署名を `List UInt8` として読み書きできます。名前空間は `SQIsign.Wire` です。
[検証手順 3.24](https://sqisign.org/spec/sqisign-20260901.pdf#page=24) の 1〜4 行目に対応します。

## バイト順と長さ

公開鍵はモンゴメリ係数と基底ヒントの順に送ります。署名は補助曲線の係数、応答行列の
4 成分（行優先）、チャレンジ、補助曲線とチャレンジ曲線の基底ヒントの順です。
係数は実部、虚部の順で、両方とも `0 ≤ a < p` を検査します。
ヒントの下位 1 ビットがフラグ、上位 7 ビットがカウンタです。
チャレンジは Algorithm 3.4 に従ってリトルエンディアンの非負整数として解釈します。

| レベル | 体の 1 成分 | 行列の 1 成分 | チャレンジ | 公開鍵 | 署名 |
|---|---:|---:|---:|---:|---:|
| I | 41 | 25 | 16 | 83 | 200 |
| III | 64 | 38 | 24 | 129 | 306 |
| V | 84 | 51 | 32 | 169 | 406 |

単位はバイトです。[Sizes](../Foundation/Isogeny/SQIsign/Wire/Sizes.lean) の `sizes` は
`levelI`、`levelIII`、`levelV` の法、応答指数、チャレンジ長から表の 15 個の値を計算し、
Lean カーネルで照合します。行列の各成分を個別にバイト単位に切り上げます。
第6章には一般の整数について 2 の補数という記述があります。署名の行列では検証手順 3 行目の
`0 ≤ a < 2^(ersp+2)` を採用し、法の非負代表をリトルエンディアンで格納します。
レベル III は 304 ビットが 38 バイトに収まるため、最上位ビットも値の一部です。

## 符号化の正規性

`decode P b = some σ` と「`encode P σ = b` かつ `normalize σ.2.matrix = σ.2.matrix`」
が同値であることを [Signature](../Foundation/Isogeny/SQIsign/Wire/Signature.lean) の
`decode_iff` で証明しています。署名の型は既存の `SQIsign.Payload` を使います。
`encode` は与えた値をそのまま書くため、署名者は `Suite.pack` で行列を正規化します。

| 性質 | 定理 |
|---|---|
| 規定長以外を拒否し、末尾の余分なバイトも拒否 | `reject_length`、`trailing` |
| 法以上の実部または虚部を拒否 | `reject_real`、`reject_imaginary` |
| 任意の行列成分で上限以上の値を拒否 | `reject_matrix` |
| 行列全体の符号が非正規なら拒否 | `reject_sign` |
| 正規な署名を往復し、受理した入力は再符号化で完全に一致 | `roundtrip`、`reencode`、`unique` |
| 公開鍵の復号と再符号化の同値性 | `Interface.readKey_iff` |
| 実際に署名者が出力する値の往復 | `Interface.pack` |

[Normalize](../Foundation/Isogeny/SQIsign/Wire/Normalize.lean) の `normalizeRows_eq` は
Algorithm 3.10 の先頭からの走査と、既存の辞書順比較が同じ行列を選ぶことを示します。
符号反転しても変わらない成分は読み飛ばし、すべて同じなら元の行列を選びます。

## 型付きハッシュ要求を使う署名ゲーム

[Interface](../Foundation/Isogeny/SQIsign/Wire/Bridge.lean) は曲線と基底ヒントの
意味上の値とバイト列の各フィールドを対応付けます。各対応は復号に失敗でき、
成功したときには双方向の一致が必要です。`Interface.verifyBytes_correct` は
`Suite.Correct` を仮定し、公開鍵と署名をどちらもバイト列にした場合にも、任意の固定ハッシュで
正しい署名が確率 1 で受理されることを示します。

* [古典 ROM](../Foundation/Isogeny/SQIsign/Wire/Game.lean) では公開鍵と署名応答をバイト列で渡し、
  最終提出に任意のバイト列を許します。復号失敗時には追加のハッシュ要求なしで拒否します。
  `Interface.play_eq` は履歴ごとの問い合わせ木の一致、`Interface.game_eq` は実験の分布の一致、
  `Interface.protocol_eq` は汎用 Fiat–Shamir ゲームとの一致を示します。
  [Interface.bound](../Foundation/Isogeny/SQIsign/Wire/Bounds.lean) は既存の
  `Geometry.bound` の分布、二つの応答、シミュレーション、OneEnd に関する仮定の下で
  ハッシュ要求数と署名要求数を増やさずに有限上界を移します。
* [量子 ROM](../Foundation/Isogeny/SQIsign/Wire/Quantum.lean) では有限レジスタに対する量子ハッシュ要求と
  古典的な署名要求を許します。`Interface.score_eq` は任意のハッシュ、履歴、量子状態での得点の一致、
  `Interface.quantumWin_eq` は成功確率の一致を示します。`Interface.quantum_bound` は
  量子ハッシュ要求が各分岐で高々 q 回なら、既存の署名アクセス付き識別実験の成功確率の
  `(2q+1)²` 倍で上から抑えます。識別実験の困難性は別に仮定する必要があります。

## ハッシュの入力と出力

[公式仕様の Algorithm 3.3](https://sqisign.org/spec/sqisign-20260901.pdf#page=19) では、
SHAKE256 に次の順でバイト列を渡します。

```text
0x53 0x51 0x49 || A_pk || hint_pk || A_com || msg
```

先頭は ASCII の `SQI` で、末尾の NUL は付きません。
[第6章](https://sqisign.org/spec/sqisign-20260901.pdf#page=98) の公開鍵の全体を使うため、
公開曲線の係数とともに 1 バイトの公開鍵ヒントも含めます。コミットメントには係数だけを使います。
署名データ中の補助曲線、応答行列、チャレンジと二つのヒントはハッシュ入力に連結しません。
メッセージに長さフィールドや終端はなく、空文字列や末尾がゼロの文字列も区別できます。

[HashInput](../Foundation/Isogeny/SQIsign/Wire/HashInput.lean) の `input_sizes` は、
メッセージより前の長さがレベル I、III、V でそれぞれ 168、260、340 バイトになることを示します。
`hashInput_eq` と `Interface.address_eq` は、固定パラメータの下で公開鍵、コミットメント、
メッセージの三つがすべて等しいことと、符号化された入力が等しいことの同値性です。
`Interface.parse_iff` は固定公開鍵に対して、この符号化で作れる入力だけを受理します。
この単射性は SHAKE256 に渡す前のバイト列に関する性質です。

[HashOutput](../Foundation/Isogeny/SQIsign/Wire/HashOutput.lean) の `outputEquiv` は
λ が 8 の倍数のとき、λ ビットのチャレンジと長さ λ/8 の全バイト列の間の全単射を与えます。
逆向きには Algorithm 3.4 のリトルエンディアン変換を使います。`output_alignment` は
全3レベルが条件を満たすこと、`output_uniform` は新しい ROM 応答のバイト列が一様になることを示します。

## バイト列を直接問い合わせる署名ゲーム

| モデル | ハッシュ要求 | 有限上界 | 漸近的安全性 |
|---|---|---|---|
| 古典 ROM | 任意長の全バイト列 | `Interface.hash_bound` | `hash_secure` |
| 量子 ROM | レジスタに収まる全バイト列の重ね合わせ | `Interface.hash_quantum_bound` | `hash_quantum_secure` |

[古典ゲーム](../Foundation/Isogeny/SQIsign/Wire/HashGame.lean) では、攻撃者、署名者、
検証者が一つのランダムオラクルを共有します。`Interface.hash_correct` は
`Suite.Correct` の下で任意の固定ハッシュについて正しい署名を受理することを示します。
`Interface.hashGame_eq` は、任意のバイト列を問い合わせるゲームと、
変換したプログラムを既存の `Suite.game` で走らせた場合の結果分布が一致する定理です。
[変換の証明](../Foundation/Isogeny/SQIsign/Wire/HashPartition.lean) では
対象の鍵に属する正しいアドレスを型付きオラクルへ渡し、異なる鍵や不正な接頭辞などの要求は
別の表に記録します。表を保持するため、同じ要求には常に同じ応答が返ります。
[有限上界](../Foundation/Isogeny/SQIsign/Wire/HashBounds.lean) はこのような要求も
ハッシュ回数に数えます。従来の分布と暗号学的仮定を使い、追加の確率損失はありません。

[量子ゲーム](../Foundation/Isogeny/SQIsign/Wire/HashQuantum.lean) では、
メッセージ長の上限を n とし、[レジスタ](../Foundation/Isogeny/SQIsign/Wire/HashRegister.lean) に
`prefixSize P + n` バイト以下の全バイト列を収めます。異なる鍵、誤った接頭辞、短い入力にも
重ね合わせで問い合わせられます。署名要求と最終提出は古典的です。
`Interface.signer_local` は一つのハッシュ値の変更が別のメッセージの署名に影響しないこと、
`Interface.opening_sum` は検証結果を復元された唯一のアドレスで集計できることを示します。
これらから同じバイト列レジスタでの署名アクセス付き識別実験に対し、量子問い合わせ数 q で
`(2q+1)²` の係数を持つ上界を得ます。識別実験の成功確率が無視できるという仮定は
このレジスタを使うプログラムについて必要です。

[漸近定理](../Foundation/Isogeny/SQIsign/Wire/HashSecurity.lean) では、パラメータに応じた
プログラム族に多項式の問い合わせ回数を要求します。古典側は変換した観測者とソルバーが
仮定の対象クラスに入ることも必要です。局所計算の実行時間は問い合わせ回数だけでは保証できません。

## 証明の境界

構文上有効な係数が超特異曲線を定めるか、ヒントが適切な基底を生成するか、
Kani の演算が成功するかは算術側で扱います。ハッシュの吸収入力と出力形式を具体化し、
安全性証明では SHAKE256 を理想オラクルとして扱います。SHAKE256 自体の実装、
鍵生成などの乱数生成用 SHAKE256 との合成、秘密鍵の符号化、C 実装との相互運用性、
実行時間の検証は含みません。[安全性定理と仮定の詳細](sqisign.md) も参照してください。

## 回帰テスト

[実行例](../Foundation/Examples/Isogeny.lean) を `lake build Foundation.Examples.Isogeny` で実行できます。
全3レベルで、署名の往復、長さ・符号・係数の不正な入力の拒否、ハッシュ入力の先頭と末尾、
所定の行列幅での左逆と右逆を確認します。例の署名バイト列は構文テスト用です。

レベル III では 38 バイト目が `0x80` の成分を正の整数 $2^{303}$ として復号します。
レベル I と V では最初の未使用ビットが立った入力を拒否します。
小体の検査では [ヒントの実例](sqisign-hints.md) と同じ $\mathbf F_{49}$ の曲線を使い、
公開鍵の3バイト `01 00 05` から得た基底を使うと、1ビットのどちらのチャレンジでも
対応する生成元の位数は 2、終端の x 座標は非零になることを証明します。
