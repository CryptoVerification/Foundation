# 秘密接頭辞 MAC の帰着コードと全実行

[最終定理](../Foundation/Constructions/Symmetric/SecretPrefixMACEndToEnd.lean)
`Foundation.Symmetric.SecretPrefixMAC.Whole.end_to_end` は、
一つの元プログラムから生成されたコード、その実行資源、実行の成功確率を一つの命題にまとめる。
元のプログラムについては呼び出し側の実装証拠を受け取る。
帰着先の機械、サービス、実行証拠、意味論との対応はこの開発で構成する。

## 証明から実行までの流れ

| 操作 | Lean で確認する箇所 |
|---|---|
| 公開ハッシュ・署名・公開圧縮を許すゲームを選ぶ | [Goal](../Foundation/Constructions/Symmetric/SecretPrefixMACGoal.lean) の `source`、`target`、`merge`、`advantage_gap` |
| 元のコードが全パラメータに対して機能することを示す | [Runtime](../Foundation/Constructions/Symmetric/SecretPrefixMACRuntime.lean) の `witness` と `source_admissible_iff` |
| 一つの ROM 前提から公開ゲームを導く | [Logic](../Foundation/Constructions/Symmetric/SecretPrefixMACLogic.lean) の `proof`、`programs_run`、`interpretation` |
| 同じコードの実行証拠を得る | [WholeReduction](../Foundation/Constructions/Symmetric/SecretPrefixMACWholeReduction.lean) の `wholeReduction`、`code_eq`、`preserves` |
| 圧縮表を保持し、実行の終了時に検証する | [Physical](../Foundation/Constructions/Symmetric/SecretPrefixMACPhysical.lean) の `device`、`decoded_run`、`emitted_joint`、`emitted_game` |
| 時間・保存量・問い合わせ増加を調べる | [Reachability](../Foundation/Constructions/Symmetric/SecretPrefixMACReachability.lean) の `active_stack`、[Costs](../Foundation/Constructions/Symmetric/SecretPrefixMACCosts.lean) の `resources`、`Physical.emitted_resources` |

### 攻撃者と入力

元の族の各要素は `PublicBudget` を満たす対話プログラムである。
ハッシュ・署名のメッセージ長と、三つの窓口ごとの問い合わせ回数に上限を置く。
最終提出には構文上の長さ制約を追加しない。範囲外でも検証を実行し、判定で拒否する。
`oversized_result` はその具体例である。

機械で実現する族については、すべてのパラメータ、乱数分岐、型の合う返答に対し、
固定のコードが [Implements](../Foundation/Crypto/Semantics/Oracle/ServiceCompiler.lean)
を満たすことを要求する。この帰納的な条件は、呼び出し側の1遷移、コイン、
送出した要求、返答を読んだ後の継続、最終提出を関連づける。
`Profile` は呼び出し側の遷移数とフレームの符号長、および二つのビット幅の多項式上界を持つ。
`source_admissible_iff` により、元の機械クラスはこの証拠を持つ族とちょうど一致する。
同じ最終結果の分布だけを実現するコードにまで拡張するには別の議論を要する。

[WholeRuntime](../Foundation/Crypto/Semantics/Oracle/WholeRuntime.lean) は、メッセージとタグの組を返す偽造実験にも、真偽値を返す二世界の対話実験にも使える。
[WholeInterface.runtime](../Foundation/Crypto/Semantics/Oracle/WholeAttack.lean) は、各世界の状態型、時間、問い合わせ上限を指定した実行を与える。
`WholeRuntime.Witness` が持つ有限コードと実行証明から許容クラスを定め、`WholeRuntime.WholeReduction` がその証拠を運ぶ。
論理への接続には [`General.Backends.Interactive.reduction`](../Foundation/Crypto/Logic/General/Backends.lean) を使う。

パラメータを $i$、ダイジェスト幅を $n$、鍵とブロックの幅を $κ$ とする。
呼び出し側は $i$ 個の 1 と終端の 0 を受け取る。
サービスは初期値と終端ブロックをそれぞれ読み取り専用の公開ビット列として受け取る。
各列の末尾1セルを含めた入力長は $(i+1)+(n+1)+(κ+1)$。
公開値の生成は入力を用意する側の仕事であり、帰着コードの一部に定数として埋め込まない。

### 生成するコードと機械

`link .simulate code` は元の命令列の末尾に1スロットを付ける純粋な
`Interactive.Compiler.suffix` である。`load_link` によりこのスロットを分離し、
元の命令番地をそのまま使える。範囲外へのジャンプの意味も `fetch` が保つ。
[構造化符号](issue14-structured-code.md) で増分は26ビット。
元の命令数を $L$、各命令の番地の上限を $a$ とすると生成後は $(10a+54)L+27$ ビット以下となる。

[実行系](../Foundation/Crypto/Semantics/Oracle/ServiceCompiler.lean) は元の
`Interactive.transition` が要求を転送し終えた位置でサービスを呼び出す。
返答は同じ呼び出し側の読込み・巻戻し状態に渡す。ビット 0 と 1 を使った先頭の指定は次の通り。

| 先頭 | 後続の列 | 動作 |
|---|---|---|
| `0 0 0` | 自己区切り付きのブロック列 | 公開ハッシュ |
| `0 0 1` | 自己区切り付きのブロック列 | 署名、署名済みリストに追加 |
| `0 1` | 圧縮入力と番兵 | シミュレータ。表と秘密の内部状態を保持 |
| `1` | メッセージとタグの積符号 | 呼び出しを終えて1回だけ最終検証 |

直通のハッシュと署名は、受け取った要求を外部の窓口に渡す。
圧縮では [一様なスタック制御](issue13-hash.md) を実行する。
前回の表の行を保持し、そのまま次の探索に使う。
`Physical.device_step` と [Implements.transport](../Foundation/Crypto/Semantics/Oracle/ServiceTransport.lean)
から、表を最後に一度だけ観測したとき、経過時間・予約量・各要求と下位呼出しの対応まで
型付きの実行と一致する。制御器は表の先頭の読取り、カーソル保持、1ビットの操作を基本操作とする。
ここでのコードはこの実行系用である。サービスを通常のテープ命令だけに展開する費用は扱わない。

### 何が同じ標本に残るか

[MergeJoint](../Foundation/Constructions/Symmetric/SecretPrefixMACMergeJoint.lean)
は一つの公開要求に対して下位呼出しのリストを記録する。表にすでに値がある場合など、
そのリストが空になることもある。
[検証までの拡張](../Foundation/Constructions/Symmetric/SecretPrefixMACMergeJointGame.lean)
では鍵、提出した組、圧縮表、署名済みリスト、検証の前後の ROM 表、検証用の返答を保存する。
`Physical.emitted_joint` は生成されたコードが理想側のこの同時分布を実現することを示す。
呼び出し側が読める値は返答だけである。実世界と理想世界を比較する段階では
`physical_gap` が成功確率の差を評価する。

### 時間・保存量・問い合わせ回数

呼び出し側の上限を $f$ 遷移、$r$ ビットとする。
[測定](../Foundation/Constructions/Symmetric/SecretPrefixMACMeasures.lean) は
各回のサービスが初めて返答可能になった時点での経過時間と呼び出し側の実遷移を足す。
外部操作は1回を1単位と数える。検証を含む上界は
`f * (uniformTime n κ f + 2) + 1`。
鍵生成、外部の署名・ハッシュ・検証器内部の計算時間は計上しない。

- `active_space` は任意の到達時点で呼び出し側と保持表を数える。
  `active_stack` はサービス実行中も、待機するフレームと全スタックの合計を抑える。
  [物理デバイスの途中状態](../Foundation/Constructions/Symmetric/SecretPrefixMACPhysicalPrefixes.lean)
  からは `Physical.active_preimage` で型付き実行に戻せる。
  `Physical.active_direct` と `Physical.active_stack` は、直通の返答と圧縮処理中の
  両方で、生の行を保持したまま同じ上限を示す。
  `peak` は途中で必要になる容量を含む予約上界である。
- `storage` はこの作業領域、生成コードの符号長、公開入力、下位通信記録、
  [同時分布の全記録の符号長](../Foundation/Constructions/Symmetric/SecretPrefixMACStorage.lean) を足す。
  最終提出のメッセージ長は `joint_answer_length` により $r$ 以下。
  `Storage.prefix_bound` と `Storage.public_prefix_bound` は各問い合わせの途中でも使える。
  セル数と符号長を合計したモデル上の保守的な評価であり、ハードウェア上のバイト数や
  観測のための直列化時間を表すものではない。
- 公開ハッシュ、署名、圧縮の上限を順に $q_H,q_T,q_C$ とする。
  下位の公開ハッシュは $q_H+q_C$ 回以下、署名は $q_T$ 回以下。
  最終検証の1回を含めて $q=q_H+q_T+q_C+1$ 回以下となる。
  下位の公開ハッシュ窓口への要求の最大ブロック数は元のハッシュ長上限と $q_C$ の大きい方で抑える。

## 安全性の解釈

`Logic.proof` の射を `Presented.programs` で解釈すると、ROM 前提の位置 0 に向かうコードが一つ得られる。
`Backends.Interactive.reduction` が同じ `wholeReduction` を証拠の変換として解釈する。
`certified` はこの解釈を登録し、`Logic.runWitnesses` が帰着後の攻撃者と同じコードの実行証拠を返す。

確率差の証明に使う `publicDistinguisher` の1要求の展開上限を $b$ ブロック、$Q=qb$ とする。
この補助プログラムの [checkProgram](../Foundation/Constructions/Symmetric/SecretPrefixMACReduction.lean)
は、署名済みまたは長過ぎる提出をすぐに拒否する。`publicDistinguisher_run` は判定結果の分布の一致を示す。
一方、`Physical.checked` はこの場合も実際に検証を行う。長過ぎる提出の保存量を評価するときは、
呼び出し側の上限 $r$ から得た `joint_answer_length` を使う。
`physical_gap` と `physical_bound` はパラメータごとに成立する。

$$
|p_{\mathrm{public}}-p_{\mathrm{device}}| \le
\frac{Q(Q+1)+2Q(Q+1)+qQ}{2^n}, \qquad
p_{\mathrm{device}} \le \frac{q_H+q_C}{2^κ}+\frac{1}{2^n}.
$$

`Growth` は三つの問い合わせ上限と $b$ が多項式で抑えられること、
十分大きい $i$ で $i≤n$ となることを要求する。さらに十分大きい $i$ で $i≤κ$ なら、
`certified_secure` と `end_to_end` が元の実行の成功確率は無視できると示す。

[圏論的な解釈](../Foundation/Constructions/Symmetric/SecretPrefixMACCategory.lean)
の `Semantics.timed` は実測時間と検証結果を持つ核に `duration` の上限を付けた射である。
`observe_clock`、`cost_observe` は観測後の同時分布と上限をそれぞれ与える。
時間を忘れて成功を観測する場合は `forget_verdict` と `expectation` により
同じ ROM ゲームと `deviceSuccess` が得られる。

## 実行例と再検査

[呼び出し側](../Foundation/Examples/ServiceCaller.lean) と
[具体的な帰着](../Foundation/Examples/SecretPrefixMACWholeReduction.lean) は、
$κ=n=i$ で 0 も含めた全パラメータに対し各窓口を実行する。

- `observed_once` は公開ハッシュへの1要求と返答の提出を検証する。
- `signing_rejected` は同じメッセージを署名後に再提出したときの拒否を検証する。
- `compression_per_run` は圧縮要求1件、下位ハッシュ1件、更新表1件を時間・保存量と同時に確認する。
  `compression_emitted` と `compression_secure` はコードの一致と元の実行の安全性を与える。

```sh
lake build Foundation.Constructions.Symmetric.SecretPrefixMACCategory Foundation.Examples.SecretPrefixMACWholeReduction
lake env lean docs/issue13-axioms.lean
lake env lean docs/issue13-example-axioms.lean
```

[全体検査](../README.md#ci-と同じ検査) は二窓口、証明の解釈、両履歴、保存量、
実行系も含めて宣言ごとの公理依存を確認する。
