# SIDH と SIKE の機能的正当性

[公開定数の照合](sike-public.md) では、非圧縮版の全4水準で実際の基底を構成しています。

**実用には使用できません。** [公式仕様の第0章](https://sike.org/files/SIDH-spec.pdf#page=4) は、両方式が安全でないと明記しています。
この検証は歴史的な非圧縮版について、正しい入力での鍵一致と、再暗号化検査が失敗した場合の挙動を扱います。
暗号学的安全性の結果としては数えません。

## 何を仮定し、何を導いたか

`import Foundation.Isogeny.SIDH` の
[幾何学的な入力](../Foundation/Isogeny/SIDH/Quotient.lean) は、代数閉包上の点群、
分離同種写像の合成則、全単射な分離同種写像による j 不変量の保存、
素数位数の一点で指定した商写像とその普遍性です。
元の有限体上の有理点だけに限った全射性は要求しません。

1. [核の計算](../Foundation/Isogeny/SIDH/Kernel.lean) では独立な捩れ基底から
   $P+[s]Q$ の位数を導きます。位数が互いに素な反対側の点は商を取っても位数を保ちます。
2. `SIDH.Geometry.Backend.quotient` は素数次数の商を繰り返し、各段階での位数、合成写像の核と普遍性を導きます。
   [商の可換性](../Foundation/Isogeny/SIDH/Square.lean) は二つの順序での合成核が一致することと、
   普遍性を二度使って得る比較写像の全単射性から証明します。
3. [曲線係数の復元](../Foundation/Isogeny/SIDH/Montgomery.lean) は
   [仕様 §1.2.1](https://sike.org/files/SIDH-spec.pdf#page=8) のゼロ検査と有理式を使います。
   曲線モデルについては係数の一意性、x 座標の非零条件、同じ x 座標を持つ点の符号と割線の公式を仮定します。
   `SIDH.Model.read` は三つの x 座標から基底を同時符号反転の範囲で復元できることを示します。
4. [`SIDH.Side.agree`](../Foundation/Isogeny/SIDH.lean) は
   [仕様 §1.3.6–7](https://sike.org/files/SIDH-spec.pdf#page=15) の両者が
   復元に成功し、同じ j 不変量を得ると結論します。

## SIKE

`import Foundation.Isogeny.SIKE` は [アルゴリズム1と2](https://sike.org/files/SIDH-spec.pdf#page=19) を明示的な乱数入力で扱います。
[Scheme](../Foundation/Isogeny/SIKE/Protocol.lean) の `roundtrip` は復号、`correct` はカプセル化の正当性です。
`accept_iff` は復号後の先頭成分だけの比較と暗号文全体の再暗号化検査が同値であることを示します。
`fallback` は正しい鍵対のもとで決定的な再暗号化の像に入らない全暗号文について、予備秘密と暗号文を
ハッシュした値を返すことを証明します。ここでは解析失敗も同じ失敗分岐に含めます。

[公開パラメータ](../Foundation/Isogeny/SIKE.lean) の4種類の法の素数性と、公開鍵・秘密鍵・暗号文・
共有鍵のバイト長をカーネルで確認しています。
ハッシュの入出力は型付きの値です。SHAKE256、最適化された同種写像計算、圧縮版、C 実装の検証は含みません。
