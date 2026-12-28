# CHK の一様多項式時間安全性を使う

`Foundation.CHK.PPT` では、同じ有限プログラムをすべての安全性パラメータで実行します。
選択的 ID-CPA 安全性と強い一回限り署名の安全性から、この機械で多項式時間に動く
攻撃者に対する CHK の IND-CCA2 安全性を導きます。二つの帰着が多項式時間を保つことは
[`Suite.preserves`](../Foundation/CHK/PPT/Family.lean) で証明済みです。

## プログラムに定理を適用する

`P` の第一段階は公開鍵を受け取り、二つの平文と保存する状態を返します。
第二段階はその状態とチャレンジ暗号文を受け取り、推測したビットを返します。
どちらも復号を要求できます。チャレンジそのものの復号は第二段階のゲームが拒否します。

```lean
module

import Foundation.CHK.PPT

open CHK.PPT Foundation.Probability

example (D : Suite) (P : Stages)
    (hi : SecureOnWithin (CHK.selective D.S) D.ibe D.I)
    (hs : SecureOnWithin OneTime.strong D.ots D.S)
    (h : ∀ n, ∃ t, WellFormed (D.layout n) P n t) :
    Negligible (fun n => guessingAdvantage (winProb (game (D.layout n) P n))) :=
  D.secure_code hi hs (D.admits_iff.mpr h)
```

`WellFormed` では、保存する状態の不変条件を選び、各段階の入出力と復号要求が
指定の表現に従うことを示します。すべての乱数と型の合うすべての応答を考慮します。
各パラメータで有限の上限があれば、[`Code.time`](../Foundation/CHK/PPT/Time.lean) が
構文から一様な多項式上限を計算します。`Suite.admits_iff` がこの結果を使います。
[`Suite.reify`](../Foundation/CHK/PPT/Game.lean) は、適合するプログラムに対して
元の IND-CCA2 実験と勝敗の分布が完全に一致する型付き攻撃者を構成します。

| 証明に与えるもの | 無視可能性 | パラメータごとの上界 |
|---|---|---|
| プログラムと `D.Admits P` | `D.secure_code` | `D.bounded_code` |
| 型付き攻撃者とクラス `D.cca` への所属証明 | `D.secure` | `D.bounded` |

[テスト用の具体例](../Foundation/Examples/PKE/CHKPPT.lean) では、すべての基本型が
一元型の方式に対して実装の証明を作り、チャレンジを再送するプログラムを検証します。
これは実行と帰着のテストです。この方式の安全性は仮定していません。

## 同じ証明からコードと上界を得る

[`CHK.PPT.proof L`](../Foundation/CHK/PPT/Proof.lean) はライブラリ `L` を固定すると
使える `Crypto.Proof` です。構文は `.binary .chk (.hyp 0) (.hyp 1)` です。
`D.signature` が規則を認証済みの二前提帰着 `D.reduction` として解釈します。

| 前提 | `(proof L).run P` が生成するプログラム | 役割 |
|---|---|---|
| 0 | [`compileIBE L P`](../Foundation/CHK/PPT/Extraction.lean) | ID を先に決め、対象外の ID の鍵を要求して復号を模擬する |
| 1 | [`compileSignature L P`](../Foundation/CHK/PPT/Signing.lean) | 署名を高々一度要求し、対象鍵で最初に見つけた新しい有効な組を提出する |

`CHK.PPT.run` が生成順を、`D.witnesses` が実行証明に付属するコードとの一致を保証します。
`D.model.sound₂` から無視可能性、`D.model.bounded₂` から具体的な上界が得られます。
両枝の損失関数は恒等写像なので、`D.loss` が返す上界は二つの前提の和
`ε n + δ n` です。

## 何を一手と数えるか

[機械](../Foundation/CHK/PPT/Machine.lean) は不変の二分木のセルを参照で共有します。
対の生成、射影、タグの判定、コイン、外部オラクルとの受け渡しをそれぞれ一手とし、
制御命令にも費用を課します。ループの反復回数は安全性パラメータです。
実行時間は実行木の各経路で数え、乱数の結果に関する最悪値を取ります。

攻撃者の各段階の上限を `T`、各基本操作の上限を `U` とします。
[`Clock.compile`](../Foundation/CHK/PPT/Family.lean) が証明する帰着後の
**一つの入口あたり**の上限は次のとおりです。

```text
fee    = 4U + 100
stage  = T × (fee + 41) + 50
budget = 2 × stage + 4U + 200
```

IBE 側には三つ、署名側には二つの入口があります。復号を模擬するローカル処理は
上限に含まれます。外部オラクル内部の計算、セルをビット列として転送する費用は含みません。
既存のテープ機械との多項式時間同値性は証明していません。

具体的な方式に適用する際は [`Suite`](../Foundation/CHK/PPT/Family.lean) に
方式族、符号化、固定プログラム群と時間上限を渡します。
[`ImplementsLibrary`](../Foundation/CHK/PPT/Interface.lean) で鍵生成、署名、検証、
ID 比較、新規性判定、セットアップ、鍵抽出、復号、暗号化の出力分布と時間を証明します。
さらに、その符号化と実行モデルのもとでの IBE と署名の安全性が前提になります。
