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

## 正規表現の保証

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

## 署名ゲームとの接続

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

ここで検査するのはバイト表現の正規性です。構文上有効な係数が超特異曲線を定めるか、
ヒントが適切な基底を生成するか、Kani の演算が成功するかは算術側で扱います。
ハッシュのアドレスは既存の曲線とメッセージの型を使います。秘密鍵の符号化、ハッシュ関数の
実装、C 実装とのバイト単位の相互運用性、実行時間はこの証明の対象外です。
[安全性定理と仮定の詳細](sqisign.md) も参照してください。
