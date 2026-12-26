# #11 分布一致で証明を閉じる

`CryptoLogic.Presented.Terminal` では、公開された観測の両側の分布が一致することを証明すると、仮定を使わずにその実験を閉じられる。計算量に関する仮定を必要とする箇所には、従来どおり仮定の出現ごとに帰着コードが残る。

| 導出 | 仮定の位置 | 帰着コードの出力 | 終端 | 損失 |
| --- | --- | --- | --- | --- |
| 一様な鍵を毎回新しく選ぶワンタイムパッド | なし | `[]` | 公開暗号文の観測分布が一致 | 0 |
| 疑似乱数生成器を使う一回暗号化 | 位置 0 を二回使用 | 左右のマスクを別々に生成 | 一様なパッドを使う中間実験 | 2 ε(n) |
| 問い合わせ 0 回のプログラム | なし | 意味論だけを扱う | 返り値を観測した分布が一致 | 0 |

## 推論、解釈、抽出

- [TerminalRule](../Foundation/Crypto/Logic/Presented/TerminalRule.lean) は `Foundation.Logic.Presentation` の有限前提の規則を利用する。各前提に型付きコンパイラを付ける。前提数 0 の場合はコンパイラの列が空になる。`Rules.programs` は文脈の圏の反対圏から `List` のクライスリ圏への関手で、カットが順序と重複を保つ `flatMap` に対応することを `Rules.emit_substitute` で示す。
- [TerminalInterpretation](../Foundation/Crypto/Logic/Presented/TerminalInterpretation.lean) の `Exact` は指定した公開入力族について観測と識別差の関係、両側の観測分布の等式を要求する。`Semantics.step` は前提数 0 ならこの等式を使い、正の前提数なら規則ごとに証明した上界を使う。`lossModel` の空和は 0 で、`sound_cut`、`loss_substitute`、`bounded`、`loss_negligible` は任意の導出に適用できる。
- [TerminalExtraction](../Foundation/Crypto/Meta/General/TerminalExtraction.lean) は仮定の出現ごとの実行証拠を `outputs` に、各終端へ渡された実行証拠を `endpoints` に残す。`emitted` は帰着コードの一致を示す。`execution_of_empty` は元の観測器の実行証拠と、各終端の実現条件 `Realized` を使う。各バックエンドはコードと資源に応じた出力分布 `actual` を指定し、許された各証拠でその分布が、全ての観測結果を `some` で包んだ分布と一致することを証明する。帰着コードが空のときも元の観測器の実行保証を保ち、少なくとも一つの終端で左右の `actual` が一致する。
- [TerminalLegacy](../Foundation/Crypto/Logic/Presented/TerminalLegacy.lean) は元の一前提・二前提の規則を、登録された証拠変換、公開入力族の等式、コンパイラ、損失とともに解釈する。`ordinary_run`、`ordinary_loss` は任意の旧導出での実行と損失の一致、`ordinary_run_ne_nil` と `ordinary_endpoints` は旧導出での帰着の非空性と終端の不在を示す。旧 `LossTree` と旧監査定理は変更していない。

## 三つの例

[OneTimePadTerminal](../Foundation/Constructions/Symmetric/OneTimePadTerminal.lean) の `observation` は `OneTimePad.perfect_secrecy` を使う。観測器の入力は、安全性パラメータと二つの公開メッセージを符号化した [ヘッダー](../Foundation/Constructions/Symmetric/PRGResource.lean) に、一回分の暗号文を続けたものになる。`actual` は有限プログラム `freshEncryptionCode` の出力を使って観測器を実行し、どちらかが時間切れなら `none` を返す。`realization` はその出力分布と高水準の観測との一致を証明する。`encryption_halts` の予算は幅 $w$ に対して $8w+2$ で、観測器の予算は別に指定する。`execution` は元の観測器の停止と分布の実現も保持する。同一鍵で複数回暗号化する実験や秘密鍵を渡す観測は含まない。

[PRGTerminal](../Foundation/Constructions/Symmetric/PRGTerminal.lean) の `hybrid_bound` は実際の左、一様な左、一様な右、実際の右の四実験に三角不等式を使う。`hybrid` では中央の差をまだ仮定として残す。`proof` は `closeIdeal` をカットして中央の項を閉じ、左右は同じ位置の PRG 仮定をそれぞれ使う。`execution` が二つの帰着証拠と一つの終端を記録する。`run_eq_presented` と `loss_eq_presented` が旧導出との一致を示す。`closed_iff` によれば、この規則集合で空の文脈から導けるのは一様な中間実験だけである。

[TerminalSecurity](../Foundation/Examples/TerminalSecurity.lean) の `ZeroQuery.model` は、問い合わせ回数が 0 である証明を持つプログラムに限り、返り値を観測した分布の一致を `BoundedQueries.zero_run_result_eq` で解釈する。`state_boundary` は同じ返り値でも隠れた状態を区別できる例である。このモデルからコード、停止時間、実行履歴全体の一致は導いていない。

## 検査

```sh
lake build Foundation.Examples.TerminalSecurity
lake env lean Foundation/Examples/TerminalSecurity.lean
lake env lean docs/issue11-axioms.lean
```

例の `#guard` は有限プログラム `[.halt]` に対して帰着が 0 個の場合と、位置列が `[0, 0]` の場合を実行する。`occurrences` は任意の入力コードに対して同じ性質を証明する。
