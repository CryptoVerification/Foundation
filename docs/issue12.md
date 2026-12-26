# #12 固定幅の理想シミュレータ

実装は `Foundation.Hash.Native.SimulatorIdealService` にある。
[入口](../Foundation/Constructions/Hash/NativeSimulatorIdealControl.lean) の
`beginRound saved request` と `step initial terminal ideal` を使う。
保持状態は実際の入力テープ、外部オラクルの私有状態、最新順の外部履歴を含む。
`saved state trace table` は一巡の境界で成立する配置を表し、
`step` が受け取る生のフレームには論理上の表を別に持たせていない。

## 入出力と停止

要請の形式は `compressionPacket query ++ [false]` で、長さは `n + κ + 2`。
最後の `false` は探索用の番兵である。返答は `value.toList` のちょうど `n` ビット。
`n` と `κ` はともに 0 を許す。
`parseQuery_none_iff` は長さか番兵が異なる列を正確に特徴づける。
その場合は `malformed_settles` により元のフレームをそのまま保持し、空列を返す。
`n = 0` のとき、返答列だけでは異常入力と正常入力を区別できない。

`round_settles` と `Resources.first_ready` は正規の保持状態から始めた任意の生の要請を対象にする。
初期の外部状態と履歴には制約を課さない。内部テープが破損した任意のフレームからの回復は対象外である。
`stopped_typed` は最初に応答可能になった時点の分布を
`compressionSimulator` の結果の写像として与える。
`packAnswer` は更新済み表、外部状態、実際の履歴、返答を一緒に運ぶ。
`stopped_support` では各停止路について時間上界とその対応が得られる。

## 実行する分岐

| 条件 | 応答と表 | 外部オラクル |
| --- | --- | --- |
| 表に同じ入力がある | 先頭の一致値を返し表を維持 | 呼ばない |
| 表になく終端ではない | 一様な値を生成し先頭に登録 | 呼ばない |
| 終端の復元に失敗 | 一様な値を生成し先頭に登録 | 呼ばない |
| 終端の復元に成功 | 読み込んだ返答を先頭に登録 | 復元したブロック列で 1 回 |

[探索](../Foundation/Constructions/Hash/NativeSimulatorIdealLookup.lean) は既存の
`lookupCode` の実際の戻り先を使う。
終端ガード通過後は物理的に表の長さを数えて反復回数を用意し、元のキーを入力テープに退避する。
退避プログラムの末尾で一度停止し、余白を含むダイジェスト領域から必要なセルを 1 個ずつ移す。
[再構成の不変条件](../Foundation/Constructions/Hash/NativeSimulatorTerminalLayout.lean)
は成功時と失敗時の両方でキー、区切り、残りと消費済みのカウンタ、表の実配置を保存する。
前駆の衝突には最初の一致を使い、循環は有限のカウンタで停止する。

成功時は実際の出力セルから要求を作る。
`hash_run` は `.call`、応答読込み、停止を経て退避先の入力テープが変化しないことを示す。
内部要求の形式は `FiniteBitEncoding.encodeList (fixedBits κ) blocks` で、
空メッセージの要求も 1 ビットを持つ。
`retrieve_run` はテープ左端へ戻り、区切りまでキーを読み出して応答の前に置き、
カウンタを越えて元の表へ戻る。登録と値の返却は
`SimulatorRememberResponse` または `SimulatorFreshResponse` と実際のビット転送を使う。

`invocation_iff` は履歴が 1 件増えることと実際の能力呼出しが起きることを同値にする。
`invocation_packet` は発生した呼出しのメッセージと返答を同定する。
`canInvoke_iff` は呼出しが可能な条件を表の未登録かつ復元成功に限定する。
同じ呼出しを再度実行する余地がないことは `specification_calls` と履歴の単調性から従う。

## 時間と記憶量

実行モデルは六つの有限ネイティブプログラムと有限個の転送状態をもつ。
プログラム部分は `Reification.timedStep` で実行し、転送は 1 セルずつ処理する。
`initial`、`terminal` と幅を固定して使う。転送制御の構造は共通だが、
各プログラムの命令と番地は幅や定数に依存する。
この実装からパラメータ全体で同一のネイティブ命令列という結論は導かない。

表長を `m`、内部要求のビット長を `r` とすると、
公開要請の検証と配置には正常時 `2 * (n + κ + 1) + 3` ステップ、
内部要求の転送には `2 * r + 2`、ネイティブ呼出しと読込みと停止には
`2 * r + 3 * n + 7`、返答の読出しには `2 * n + 2` を使う。
`r ≤ m * (2 * κ + 2) + 1` である。
`roundLimit n κ m` はガード、検索、退避、復元、キー回収、登録、
各制御の切替を含む一巡の共通上界である。
外部能力は 1 回の遷移で状態を更新し、能力側のデコード、計算、返答の符号化にかかる内部時間は含めない。

`execution_costed` は最初の応答可能時刻を使う。
[呼出元との接続](../Foundation/Constructions/Hash/NativeSimulatorIdealHandler.lean)
の `waiting_costed` は、呼出元が既に要請を送出済みの配置から、制御の受け渡し 1 ステップ、
実際の処理時間、返答長を `b` とした `3 * b + 4` ステップを合計する。
`waiting_typed` と `waiting_law` は更新済み保持フレームと再開後の呼出元を返す。

[保存量](../Foundation/Constructions/Hash/NativeSimulatorIdealResources.lean) の
`Resources.peak_with_terminal` は各到達可能な途中状態の実符号長を、
初期状態とそこから到達する一つの終了状態の外部記憶量を含めて評価する。
`Resources.encoded_peak` は初期状態と、そこから長さ `m` 以下のメッセージで
1 回呼び出した後の状態に既知の符号長上界があれば、その数値を使える。
任意の外部状態に一律の成長則を要求しない。
実際に使った番地、空白を含むテープ、履歴、処理中の列、入力、出力を数え、
命令列には `StructuredCodeStorage.codeEncoding` を使う。
六つのプログラムの命令数の合計は `78 * n + 55 * κ + 271` である。

[具体例](../Foundation/Examples/NativeSimulatorIdealService.lean) は重複キー、通常の未登録、
自己循環、前駆の衝突、空メッセージ、不正な番兵、両幅 0 の場合を検証する。
[公理監査](issue12-axioms.lean) は主要な実装定理と全例を完全修飾名で列挙している。
