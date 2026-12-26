# #14 対話コードの符号長と実行途中の保存量

現行の [StructuredCodeStorage](../Foundation/Crypto/Semantics/Oracle/StructuredCodeStorage.lean) にある命令ごとの符号化を使う。ネイティブ命令は偽のタグと命令の各フィールド、`.call` は真のタグと固定の `.halt` フィールドを持つ。命令の境界とリスト終端は [FiniteBitEncoding.list](../Foundation/Crypto/Semantics/Machine/ListEncoding.lean) が保持する。旧 `EncodedStorage.codeEncoding` と固定コードについての停止・安全性定理はそのまま利用できる。

## 連結と番地移動

[StructuredCodeEncoding](../Foundation/Crypto/Semantics/Oracle/StructuredCodeEncoding.lean) の `roundtrip` は任意のコードで復号後に元の命令列が得られることを示す。`L(c)` を符号長、`m(c)` を命令数、`A(c)` を命令ごとの最大ジャンプ先番地の総和とする。飛び先がコードの外にあっても番地を数える。

| 操作 | 成り立つ関係 |
| --- | --- |
| 任意の命令列 | `m(c) + A(c) ≤ L(c) ≤ 10 A(c) + 54 m(c) + 1` |
| 全ての番地が `B` 以下 | `L(c) ≤ (10 B + 54) m(c) + 1` |
| 連結 | `L(a ++ b) + 1 = L(a) + L(b)` |
| 全絶対番地を `d` だけ移動 | `L(moved c) = L(c) + d · W(c)` |
| 実際の `CodeRelocation.host a b` | `L(host a b) + 1 = L(a) + L(b) + m(a) · W(b)` |

`W(c)` は jump 1 個につき 4、branch 1 個につき 10 を加えた値。他の命令では増えない。単項の番地だけでなく、積の最初のフィールドとリスト要素を区切るビットも数える。純粋なネイティブ命令列に対話用タグを付けた場合の増分は 1 命令あたり 6 ビットである。

[StructuredCodeFamilies](../Foundation/Crypto/Semantics/Oracle/StructuredCodeFamilies.lean) の `PolynomialCode.iff_encoded` では、命令数と番地合計がともに多項式で抑えられることと、構造的な符号長が多項式で抑えられることが同値になる。`append`、`relocate`、`host`、`compiled` が生成後の条件を与える。`compiler_length` は既存の対話コンパイラの各構成子に対応する加算上界を示す。

## どの状態を数えるか

- 公開対話の `family_peak` では、パラメータに依存するコード、オラクル状態の符号化、初期状態、実行時間上界を許す。オラクル状態の増分と応答長の証拠の下で、全ての到達可能な接頭辞でコード、テープ、実際の転送バッファ、履歴、外部状態が同じ多項式で抑えられる。
- [StructuredPrivateStorage](../Foundation/Crypto/Semantics/Oracle/StructuredPrivateStorage.lean) は鍵生成コード、ネイティブコード、対話コードの三つを構造的に保持する。保存中の呼出し側と初期化中の状態を含む。`peak` では旧上界から旧コード長の項を両辺で相殺し、新しい三つの符号長だけを加える。
- [StructuredPacketStorage](../Foundation/Crypto/Semantics/Oracle/StructuredPacketStorage.lean) は呼出し元とネイティブコードが変わる場合のパケット処理の上界を与える。非線形な保存量の式では、実際のサイズ上界に適用した後の多項式性を条件にする。
- [StructuredHashCode](../Foundation/Constructions/Hash/StructuredHashCode.lean) と [StructuredHashStorage](../Foundation/Constructions/Hash/StructuredHashStorage.lean) は具体的な符号長を二つの既存実行系に適用する。`specialized_peak` はメッセージを含む特殊化コードと理想圧縮表を数える。`world_peak` は実行時入力を読むハッシュ窓口と圧縮窓口の両コード、呼出し側、共有表、既存の履歴、保持制御器を数える。`service_peak` は実際の終了時の状態にも適用できる。`world_polynomial` の仮定には公開幅、初期サイズ、既存の履歴の符号長、呼出し側コード、時間、外部状態増分、応答長がある。

これらは数学的な符号長の上界である。符号化を実行する処理には別途コードと時間の証明が必要になる。コード族の長さを抑えても、パラメータによらず単一の実行コードが存在することは保証されない。

[具体例](../Foundation/Examples/InteractiveStructuredCodeEncoding.lean) は `.call`、停止、jump、branch の混合コードを復号する。元の 161 ビットは全番地を 3 だけ移動すると 203 ビットになり、2 命令の前置コードとリンクすると 241 ビットになる。長さ検査には範囲外のジャンプと可変長の生成コードも含む。[公理検査](issue14-axioms.lean) で主要定理を列挙する。
