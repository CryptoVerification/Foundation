# ROM の問い合わせ意味論から帰着コードまで

## 到達点

問い合わせ意味論の `prefixFreeMD_query_indifferentiable` と
`SecretPrefixMAC.public_constructed_security` を起点に、固定幅の理想サービス、
幅を実行時に読む二窓口機械、秘密接頭辞 MAC の帰着コンパイラを検証した。
[最終定理](../Foundation/Constructions/Symmetric/SecretPrefixMACEndToEnd.lean)
`Whole.end_to_end` は元の呼び出し側の実行証拠から、証明が生成するコード、
その資源上界、実行で測る確率差と安全性を与える。

## 検証の順序

1. **固定終端ガードと失敗路を接続する。**
   `NativeSimulatorTerminalGuard.code` は固定の terminal に依存する。
   検査するのは terminal の反転ビット列と true マーカーのみであり、
   問い合わせの連鎖値を IV と一致させる条件は入れない。
   `actual_eq_expected_iff` が `terminalMessage` の入口述語との厳密な対応を与える。
   `accepted_run`、`rejected_run` は入力表と全セルを保持する。
   不一致後は `OutputSeekFlag.recover` で元のフラグ位置に復帰し、
   `NativeSimulatorNonterminalFresh.rejected_after_rewind` が既存の乱数生成・表追加へ接続する。
   各継続コードは `CodeRelocation.host` で結合し、不一致路の内部番地も正しく移す。

2. **前駆辺を一つ選ぶ表走査。全表反復・最初の一致・停止・資源評価まで証明済み。**
   `RawTapeEquality.component` は固定14命令で、生の応答フィールドと、
   空白で終わる実行時ターゲットを比較する。
   幅の一致を入口条件として、入力表の次のマーカー・全接尾辞を保存する。
   `NativeSimulatorPredecessorRecord.run` は元の record marker・delimited key を
   実際の移動命令で越えて、この比較器へ入る。
   `NativeSimulatorPredecessorFilter.guarded_run` は表末尾の false マーカーを先に判定し、
   非空項目では false のデータマーカー／true の終端マーカーを実際の命令で選別する。
   `skipRemaining_run` は終端項目を飛ばし、`toResponse_run` は候補の応答位置へ進む。
   `RawTapeEquality.return_run` は実際の halt を return jump に変え、`first_joint` は
   実際の最初の停止時刻を保証する。
   `NativeSimulatorPredecessorCandidate.select_run` は実際の比較フラグによる制御分岐を証明し、
   `rejected_next_run` は不一致後のターゲット復元と次の継続入口までを同一コードで実行する。
   `NativeSimulatorPredecessorStep` は発見・表末尾・不一致・終端スキップの4停止箇所を持つ一巡。
   `NativeSimulatorPredecessorLookup` は不一致・終端スキップの停止のみを先頭への実際の jump に変える。
   同じ `5*n+4*κ+29` 命令のコードが任意の有限表を走査し、`dataEdges.lookup` と同じ最初の一致を選ぶ。
   `selected_layout` は選ばれた項目の符号化キーと残り表の物理配置を保証する。
   時間は `table.length*(8*n+2*κ+14)+n+3` 以下で、正確な最初の停止時刻と
   全途中状態・停止状態の符号長上界も証明した。
   `NativeSimulatorPredecessorExtract.run` は選択キーから previous/block を通常命令で取り出す。
   `NativeSimulatorPredecessorLookupExtract.run` は found halt を実 jump に変え、検索と抽出を合成する。
   合成コード長は継続を除いて `14*n+18*κ+44`、成功時間は
   `table.length*(8*n+2*κ+14)+8*n+10*κ+16` 以下。辺欠落の halt は保持する。

3. **再構成ループを通常命令へ落とす。入口契約からの反復・停止・全状態資源評価まで証明済み。**
   `MessagePrefixLoop.find_eq` は先頭から最初の一致を選ぶことを証明する。
   `run_eq` の不変条件は、残り fuel・現在 target・回収済み suffix に対して
   `run.message = (messagePrefix fuel target).map (fun blocks => blocks ++ suffix)`。
   前駆辺を見つけたら block を suffix の先頭へ積むので、最後にブロック列を再反転する必要はない。
   `run_bounds` は最大 fuel 回の探索、最大 `fuel * table.length` 回のレコード検査を保証する。
   これはレコード単位の参照費用であり、CPU 遷移予算ではない。
   `NativeSimulatorPredecessorLookupExtract.reconstruct_step` は実検索・抽出の出力が
   raw previous と `encodeList (fixedBits κ) (block :: suffix)` になることを証明する。
   target 前の `[none]` と古い target セルは実書込みで消費する scratch、右の suffix は保持する。
   `NativeSimulatorReconstruct.cycle_run` は選択 record marker から表先頭への実巻戻し、
   固定 IV 比較、入力テープ上の unary fuel 消費、次の反復への実 back-edge を同一コードで接続する。
   コード長は `17*n+18*κ+69`、表長・fuel に依存しない。IV 判定は fuel 消費より先に行う。
   `run` / `run_at_budget` は任意の衝突・循環を含む有限表で参照ループと同じ結果を返して停止する。
   `reconstruct_eq` / `message_law` は元 `messagePrefix` と機械観測分布の一致を保証する。
   遷移上界は `(fuel+1)*(table.length*(17*n+8*κ+26)+20*n+10*κ+50+6*(fuel+used))`。
   `encoded_peak` / `encoded_finish` は全途中状態／停止状態のコード・counter・表・両テープ・外部状態・履歴を評価する。
   IV 到達は空メッセージを含む成功、辺欠落・fuel 消尽は失敗。
   衝突・循環があっても参照実装と同じ結果になることを要求する。
   `ReverseOutputCopy.run` は片方のヘッドを左、もう片方を右へ動かすコピー部品を提供する。
   コピー先の空白領域は別途実際の命令で確保する必要があり、無料ではない。

4. **理想ハッシュ呼出しと表更新を接続する。**
   `NativeSimulatorTerminalFuel.accepted_run` は終端ガード成功路からの実行時表長計数・unary counter 初期化を接続する。
   同じ有限コードで全レコードを数え、input は `UnaryFuel.tape table.length 0 tableCells` になる。
   元 query は保持し、一時 output counter は実消去する。成功時間は
   `table.length*(12*n+8*κ+29)+n+2*κ+18`。全途中状態の符号長も評価する。
   `NativeSimulatorFuelPrepare.with_reconstruct_law` は、target と encoded empty suffix を供給した入口から
   実 fuel 初期化・再構成を合成し、元 `messagePrefix` と観測分布の一致を証明する。
   `NativeSimulatorKeyProtect.run` は counter-ready 出口から元 packet を input の fuel 終端空白の外へ
   実コピーし、表先頭へ戻ってから output に空 suffix を配置する。
   `UnaryFuel.counterWith` / `NativeSimulatorReconstruct.startWith` の保存領域契約が、
   各反復境界と全停止路で元キーを保持する。同じ再構成コード・遷移予算を使う。
   `NativeSimulatorTerminalReconstruct.accepted_law` / `stopped_key` は終端ガードから再構成停止までを
   同一コードで接続し、外部状態・全履歴・保存キー・`terminalMessage` の結果を同時に保証する。
   コード長は `31*n+33*κ+131+rejected.length`、全途中状態の符号長も評価する。
   [固定幅のサービス](issue12.md) は復元に成功したときだけ `.call` を行う。
   退避キーの回収、返答の読込み、表の更新、呼び出し側の再開まで含めた。
   `SimulatorIdealService.stopped_typed` は既登録、非終端、復元失敗、復元成功の四分岐を
   `compressionSimulator` に接続する。`stopped_law` は不正な要求の扱いも含む。

5. **二窓口と全実行を接続する。**
   [幅に依存しない機械](issue13-hash.md) では、初期値と終端ブロックを公開スタックで受け取る。
   `Dual.adaptive_joint` は各窓口の操作を任意の有限対話へ移し、
   `Dual.linked_joint` と `Dual.linked_run` は元のコードから生成したプログラムに適用する。
   `Dual.linked_resources` と `Dual.linked_peak` は要求転送、受付、復元と応答を含み、
   待機中の呼び出し側と実行中のサービスの保存量を足し合わせる。

6. **MAC の帰着を認証済み論理に登録する。**
   [秘密接頭辞 MAC の帰着](issue13.md) では、
   `Whole.wholeReduction` の `mapWitness` が任意の元の実装証拠を変換する。
   `code_eq` はそのコードが純粋なコンパイラの出力であることを保証する。
   `Physical.emitted_joint` は保持表、結果、両履歴、署名リスト、最終検証を結び、
   `physical_gap` が実行の成功確率の差を評価する。
   `Logic.interpretation` は `Backends.Interactive.reduction` を通じて
   `Crypto.Proof` に対するコード・証拠・安全性の解釈を与える。

## モデルの範囲

第4段階では幅ごとの有限命令列と転送制御を使う。
第5、6段階では、全パラメータで同じ命令列を持つ呼び出し側と
有限スタック制御、専用のサービス選択スロットを備えた実行系を使う。
一つのテープ機械用の命令列への平坦化や、その変換費用の保証は含まない。
機械の時間は外部オラクルと検証器の内部計算を含まない。
[検査手順](../README.md#ci-と同じ検査) で実行例と公理依存をまとめて確認できる。
