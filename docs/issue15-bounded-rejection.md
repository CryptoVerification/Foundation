# #15 実行時に試行上限を指定する棄却サンプラ

[固定コード](../Foundation/Crypto/Semantics/Machine/BoundedRejectionSampling.lean) は 54 命令で、全ての入力に対して全分岐が停止する。入力は `1^r ++ [false] ++ q.bits` で、試行上限 `r` は一進表現、正の法 `q` は下位ビットから並べる。区切りを消した後、候補を作るたびに未使用の 1 を一つ 0 に書き換える。棄却時には候補の全セルを消し、読み書きヘッドを戻す。

| 入力または分岐 | 停止した出力テープ |
| --- | --- |
| 区切りなし、法が空、法の最上位ビットが 0 | `[]` |
| 試行上限 0、または全試行で棄却 | `[]` |
| 法 1、上限が正 | 乱数を使わず `[false]` |
| 法が 2 以上で候補が法未満 | 法と同じ正のビット幅で候補を出力 |

[実行意味論](../Foundation/Crypto/Semantics/Machine/BoundedRejectionSemantics.lean) の `eval_valid`、`eval_invalid`、`eval_missing` がこの区別を与える。評価器の返り値では失敗が `some []`、時間切れが `none` となる。`halts` で時間切れを排除してから、`sample` が空のテープを観測可能な失敗 `none` に読む。全入力長を `N` とすると、時間上界は `16N + 16 + N(16N + 16)`。各時点でコード、制御位置、両テープを構造的に符号化した長さを `peak` で評価する。これは数学的な符号長の評価で、直列化の実行費用は含まない。

## 成功と失敗を一緒に比較する

[有限試行の証明](../Foundation/Crypto/Semantics/Machine/BoundedRejectionLoop.lean) の `loop` は、実カウンタが尽きるまでの挙動を既存の `trialWeights` と一致させる。法が 2 以上なら、幅を `w` として失敗確率は `((2^w − q) / 2^w)^r`。法 1 は表の特別な分岐を使う。

[RejectionApproximation](../Foundation/Crypto/Semantics/Machine/RejectionApproximation.lean) の `sample_complete` は失敗時だけ旧コードの極限分布から引き直すと、元の一様分布を得ることを示す。この引き直しは結合を構成するための証明上の操作であり、有限コードでは失敗をそのまま返す。成功した出力の確率を再正規化しない。

[TruncatedExecution](../Foundation/Crypto/Semantics/Machine/TruncatedExecution.lean) の `Agrees` は成功した値が一致する関係を `RelLift` で分布に持ち上げる。`Agrees.gap` は任意の確率的な後処理と事象について、観測確率差が失敗確率以下であることを示す。`sample_gap` と `uniform_observers` ではこの差が正の全ての法について `2^(-r)` 以下になる。

[適応的呼出し](../Foundation/Crypto/Semantics/Machine/RejectionAdaptive.lean) では、それまでの出力履歴で次の法と上限を選べる。`step_bound` は各履歴での一回の条件付き評価を与える。`adaptive_bound` は、理想遷移で到達可能な履歴ごとに法が正で上限が少なくとも `r` なら、失敗時に中止する最大 `k` 回の呼出しで、全失敗確率と観測確率差をともに `k · 2^(-r)` で抑える。成功した遷移が理想側でも到達可能なことを結合から導く。呼出し間の独立性は仮定しない。

## 資源と安全性

[RejectionResources](../Foundation/Crypto/Semantics/Machine/RejectionResources.lean) では、法のビット幅と試行数に多項式**上界**があれば、実行時間と保存量に多項式上界がある。一方、試行数が十分大きな `n` で `n+1` 以上なら、誤差が無視できる。`repeated_negligible` は多項式回の呼出しにも適用できる。試行数を常に 0 とすると多項式時間でも失敗確率は 1 になる。

[一回暗号化の実験](../Foundation/Constructions/Symmetric/BoundedRejectionPad.lean) は幅 `w` に対して法 `2^w` で有限サンプラを実行し、成功時に下位 `w` ビットを鍵として既存の XOR コードを実行する。比較相手は `OneTimePad.Native.ciphertext_uniform` で一様性が証明済みの新しい暗号文である。失敗は公開される。`advantage_le` は識別差を `Native.goal` の識別差と `2^(-r)` の和で抑える。帰着先の識別差は 0。幅 1 では失敗の有無だけを観測してこの上界を達成できる。

[帰着の証明書](../Foundation/Constructions/Symmetric/BoundedRejectionPadCertificate.lean) の `certified` は恒等コンパイラで観測者のコード、全分岐の時間上界、入力長の証拠を帰着先に保つ。`target_resources` は同じ観測者を両側で実現する一つのプログラムについて、任意入力での停止と、各要求での安全性パラメータに対する多項式上界を与える。要求は失敗タグか幅 `w` の暗号文で、公開入力とパラメータを含む機械入力長は `n + 8w + 7` 以下。`linear_security` は多項式幅と `r(n)=n+1` で二つの呼出しの時間上界、要求全体の入力長上界、安全性を与える。実験が担当する鍵の変換、入力の組み立て、実行の切替えを含めた単一プログラムの時間までは主張しない。

[具体例](../Foundation/Examples/BoundedRejectionSampling.lean) は法 3 で二回棄却して 107 遷移以内で停止する場合、二回目に受理して 89 遷移以内で停止する場合、二回失敗する確率 `1/16`、適応的な法の選択、幅 1 の識別差を含む。[公理検査](issue15-axioms.lean) は実行、分布、資源、帰着の宣言を列挙する。
