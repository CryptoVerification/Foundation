# #13 理想ハッシュと公開圧縮の二窓口

`Foundation.Hash.Native.SimulatorUniform` に、実行時に公開ビット列を読む圧縮サービスと、
そのサービスを理想ハッシュと共有する `Dual` を実装した。
入口は [NativeIdealWholeExecutionLink.lean](../Foundation/Constructions/Hash/NativeIdealWholeExecutionLink.lean)。
`Dual.linked_joint` は、元の呼出し側の実装証拠から、生成したコードを実行したときの
最終回答、私有状態、各ラウンドの公開履歴と下位呼出し履歴の同時分布を与える。
`Dual.linked_run` はその分布を [idealWorld](../Foundation/Constructions/Hash/OracleWorlds.lean) に接続する。

## 量化する対象と公開入力

- `n` はダイジェストのビット幅、`κ` はブロックのビット幅で、どちらも 0 を許す。
  初期値 `initial : Bits n` と終端ブロック `terminal : Bits κ` は
  `initial.toList` と `terminal.toList` の二つの公開スタックとして供給する。
- 任意の `State : Type` と `ideal : Oracle (List (Bits κ)) (Bits n) State` を許す。
  応答が確率的でも、呼び出すたびに私有状態が変わってもよい。
  圧縮表は有限リストで、初期表の空性、キーの一意性、前駆関係の非循環性を仮定しない。
- `Dual.adaptive_joint` と `Dual.adaptive_run` は、任意の結果型と、
  要求が `Request n κ`、返答がビット列の任意の `CryptoOracle.Program` に適用できる。
  初期の下位履歴も任意である。継続による次の要求の選択と局所的なコインを許す。
  この段階では、継続自体の機械時間は測らない。
- 有限コードの定理は、`Bits n` の返答を受け取るプログラムと、
  [ServiceCompiler.Implements](../Foundation/Crypto/Semantics/Oracle/ServiceCompiler.lean)
  を満たす任意の呼出し側を対象とする。証拠は元のコード、初期入力、
  呼出し側の時間・記憶量上界、全応答分岐に対する振る舞いを結び付ける。
  コード生成の引数は元のコードだけである。

### 要求のビット配置

`Dual.codec` は以下の `packet` を問い合わせとして使う。
外側の実行系はさらに先頭の 1 ビットで、問い合わせと最終回答の提出を区別する。

| 操作 | 呼出し側が送出する列 | サービスに渡る列 |
| --- | --- | --- |
| ハッシュ直通 | `false :: false :: hashRequest blocks` | `false :: hashRequest blocks` |
| 公開圧縮 | `false :: true :: rawQuery key` | `true :: rawQuery key` |
| 最終回答 | `true :: encode answer` | 実行系が受理して終了 |

`hashRequest` は区切りを含むブロック列の符号で、ブロック数を `d` とすると
長さは `d * (2 * κ + 2) + 1`。空メッセージは `[false]` になる。
`rawQuery` はダイジェスト、マーカー、ブロック、末尾の `false` を順に並べた
`n + κ + 2` ビットである。両窓口の返答は `n` ビットである。
リンク後は `Reached.residual` と `Implements.packet` が各到達点で正規の入力形式を保証する。
`Dual.peak_bound` の途中状態の上界は任意の生の入力列について成り立つ。
参照分布との一致は正規に符号化された要求について述べている。

## 実行モデルと #12 との対応

[固定幅の実装](issue12.md) は、幅と公開定数に応じた六つのネイティブプログラムを使う。
[Window](../Foundation/Constructions/Hash/NativeIdealWholeExecution.lean) はこの実装と
直通のネイティブ呼出しを同じテープ上で組み合わせる。
`windowCosted_eq` により、その一巡の結果は `worldLaw` に一致する。

[Stack.tick](../Foundation/Constructions/Hash/NativeSimulatorUniformControl.lean) は、
有限個の制御タグと、ビットスタックや表のカーソルを持つ固定個数のレジスタからなる。
表の行は固定個数のスタック参照で構成し、行リストは不変とする。
先頭の読出し、先頭への追加・取出し、既存カーソルの保持は定数時間の操作である。
一遷移で扱うセル数には幅によらない上限がある。比較と転送はビットごとに進む。

1. `.digest` と `.payload` は公開列と要求を並行して読み、キーを保存する。
   公開列の終端がフィールドの境界を決める。表探索は先頭の一致を採用する。
2. 未登録の終端入力では、目標値と初期値を比較してから、表をたどって前駆を探す。
   反復の残り回数は元の表への別のカーソルで表す。
   一反復ごとにこのカーソルを一行進めるので、循環でも停止する。
   復元したブロックを要求の先頭に書き足す。
3. 復元成功時は作成した要求を実テープへ転送し、
   [hashProgram](../Foundation/Constructions/Hash/NativeSimulatorTerminalHashCall.lean)
   の固定二命令 `[.call, .native .halt]` を `Reification.timedStep` で実行する。
   復元失敗時や非終端の未登録入力では公開初期値のスタックを数えながら公平なビットを生成する。
   未登録のどちらの経路でも、保存したキーと応答を先頭に登録して返す。
4. [Dual.tick](../Foundation/Constructions/Hash/NativeIdealWholeExecutionUniform.lean)
   は先頭ビットで窓口を選ぶ。直通経路は元の表を保持したまま、空の作業表で同じ
   要求転送、呼出し、読込み、出力処理を使う。`Dual.unload` で一時的な応答行を破棄し、
   保持していた表を次回へ渡す。両経路とも実際の外部状態と呼出し履歴を更新する。

固定幅版の `compressionCosted_eq` と一様版の `uniformCompressionCosted_eq` は、
経過時間を射影で除いた同じ `compressionLaw` を与える。
[Reply](../Foundation/Constructions/Hash/NativeSimulatorUniformReply.lean) は
更新済みの表、理想サービスの私有状態、その一巡で実際に生じた要求と応答、返答値を持つ。
`compression_projection` で呼出しの記録を除くと `compressionSimulator` が得られる。
各実装の実時間は各々の停止時刻から得る。

パラメータを変えても `Stack.tick` と `Dual.tick` の制御および二命令のイメージは共通である。
[リンク](../Foundation/Crypto/Semantics/Oracle/ServiceCompiler.lean) は元のコードに
`.simulate` 用の 1 スロットを加える。ローダはこのスロットを取り除いた番地空間で
元のコードを実行し、転送済みの要求をサービスへ渡し、応答を元の読込み制御へ戻す。
一様性の主張は、このスタック制御とサービスベクトルを備えた実行系に関するものである。
スタック操作を単一テープの命令列に展開したときの費用は対象外である。

## 分布と履歴の読み方

[Dual.stopped_eq](../Foundation/Constructions/Hash/NativeIdealWholeExecutionAdaptive.lean)
は最初の応答可能状態での分布を与える。実フレームの下位履歴は最新順である。
`Dual.physical` は毎回、前回の `Stack.Rows`、私有状態、下位履歴を引き継ぐ。
`Dual.adaptive_joint` で結果、公開履歴、この保持状態を一緒に追える。
`Dual.adaptive_run` で保持状態を表と理想サービスの私有状態に射影すると、
返答をビット列で観測する `idealWorld` の対話に一致する。

[リンク用の handler](../Foundation/Constructions/Hash/NativeIdealWholeExecutionService.lean)
は各回の下位履歴を空から測り、その回の記録を呼出し側へ引き渡す。
`Dual.linked_joint` の `rounds` は実行順で、各項は
`((公開要求, 公開返答), 下位の要求応答列)` である。
表ヒットや局所乱数のみの回は下位の列が空になる。公開要求には窓口の選択ビットが残る。
`Dual.linked_run` はラウンドごとの下位の列を除き、回答と公開履歴を符号化した
`idealWorld` の分布を得る。最終回答の符号化関数 `encode` に単射性を要求しない。

## 資源の単位と上界

### 時間

`runToBoundary` は最初の応答可能状態までの実遷移数を返す。
`Settles` に現れる共通の時刻は、全分岐がそこまでに停止することを示す解析上の上界である。
要求の構築、ネイティブ送出、応答読込み、表の更新、呼出し側での読込みをそれぞれの実行系で数える。
外部能力の呼出しは 1 遷移で、能力内部の計算、型付き要求の復号、返答の符号化は外部に置く。

表長を `m`、下位への要求長を `r`、サービスへ渡る公開列の長さを `l` とする。
[時間上界](../Foundation/Constructions/Hash/NativeSimulatorUniformLimits.lean) の主な項は次のとおり。

| 項 | 遷移数またはその上界 |
| --- | --- |
| 有効な圧縮要求の読取り | `n + 1 + (κ + 1)` |
| 前駆復元の一反復 | `(n + 1) + (m * (n + 2) + 1) + (κ + 1)` |
| 下位要求の転送、呼出し、返答処理 | `transferTime n r = (2*r + 2) + (2*r + 3*n + 7) + (2*n + 4)` |
| 圧縮一巡の全分岐 | `uniformTime n κ m` |
| 二窓口の一巡 | `Dual.budget n κ m l = uniformTime n κ m + transferTime n l + 1` |

### 記憶量

[Stack.cells](../Foundation/Constructions/Hash/NativeSimulatorUniformSpace.lean) は
スタックのビット、表の行、カーソルの保持先、履歴、ネイティブ制御中のテープと番地を数える。
表の各行にはキー、値、行の区切りを含めて `2*n + κ + 2` セルを計上する。
共有されたリストの末尾も参照ごとに数える。
[Dual.cells](../Foundation/Constructions/Hash/NativeIdealWholeExecutionResources.lean) は
直通時の保持表と作業表を両方含む。外部能力の抽象状態そのものと読み取り専用のコードは別資源である。

`Stack.tick_growth` と `Dual.tick_growth` が示す最大保持長の一遷移での増加は `n + 5` 以下。
圧縮単独で先行履歴が空なら `uniformCompression_space` は全途中状態について
`uniformSpace n κ m` を与える。二窓口では先行履歴の `ControllerExtent.traceExtent` を
`p` として、次の上界をすべての到達可能な途中状態に適用できる。

```text
b = n + κ + m + l + p + 1 + Dual.budget n κ m l * (n + 5)
Dual.peak n κ m l p = 2048 * (b + 1) * (b + 1)
```

### リンク後の全実行

元の呼出し側の遷移予算を `f`、その局所構成の符号長上界を `room`、
初期表長を `m₀` として `M = m₀ + f` と置く。表は一回あたり最大一行増える。
送出時のフレームに要求が実在することから `l ≤ room` が従う。
[Dual.linked_resources](../Foundation/Constructions/Hash/NativeIdealWholeExecutionLink.lean)
は支持集合上の全結果について以下を保証する。

| 計測対象 | 上界 |
| --- | --- |
| 実時間 | `f * (Dual.budget n κ M room + 1)` |
| 同時保持量 | `room + Dual.peak n κ M room 0` |
| 公開ラウンド数、下位呼出し数 | それぞれ `f` |
| 下位の要求と返答の総ビット数 | `f * (room + M * (2*κ + 2) + 1 + n)` |

同時保持量は呼出し側の符号ビット数とサービスのセル数を加えた評価である。
`Dual.linked_peak` は任意の到達可能なサービス入口から、待機中の呼出し側と
サービス途中状態を同時に評価する。資源計測用の履歴全体は観測値として扱い、
各回に実際に保持する下位履歴と呼出し側のフレーム内の履歴は記憶量に含める。
`Dual.budget_polynomial`、`Dual.peak_polynomial` と各 `_mono` は、
入力の各上界がパラメータについて多項式で抑えられる場合に使える。

## 具体例の辿り方

[NativeIdealWholeExecutionExamples.lean](../Foundation/Constructions/Hash/NativeIdealWholeExecutionExamples.lean)
の `Dual.Examples.four_rounds` は `n = κ = 1`、初期表が空で外部カウンタが 0 の場合を扱う。
カウンタが 1 のときだけ能力は 1 を返す。最初の返答が 0 のときだけ後続三回へ進む。

| 順番 | 公開要求 | 返答 | 下位要求 | 直後のカウンタ |
| --- | --- | --- | --- | --- |
| 1 | ハッシュ直通、ブロック 0 一個 | 0 | ブロック 0 一個 | 1 |
| 2 | 初期値からの終端圧縮 | 1 | 空メッセージ | 2 |
| 3 | 同じ終端圧縮 | 1 | なし | 2 |
| 4 | ハッシュ直通、空メッセージ | 0 | 空メッセージ | 3 |

三回目の応答は二回目に保存した表から得る。四回目の直通ではその表を保持する。
最終表は一行、下位履歴は既存の `prior` の前に三件が最新順で加わる。

同じファイルの `Dual.Examples.Concrete` では両幅を 0 とし、実際のコード `caller` から始める。
`commands` がビット列をテープに書いて `.call` を実行する。
`[false, false, false]` が空メッセージの直通、
`[false, true, true, false]` が終端圧縮で、この要求を二度送る。
最後の `[true]` は空の回答の提出である。

- `implements` は送出、反転、応答読込みを含めた 72 遷移の呼出し側を検証する。
- `linked_trace` は生成イメージでの公開三回と下位二回、更新表、最終カウンタ 2 を同時に検証する。
- `linked_bounds` はサービス時間を加えた全実行に資源上界を適用する。

[公理監査](issue13-hash-axioms.lean) は上記の例を含む 105 宣言を完全修飾名で列挙している。
