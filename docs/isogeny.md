# 同種写像暗号の形式検証

`import Foundation.Isogeny` で以下の方式をまとめて使えます。個別の方式だけを読み込む場合は表の入口を使います。
正当性は秘密値や固定したハッシュ関数を任意に選んだときの等式です。安全性の定理はゲーム間の確率の比較と、
明示した計算仮定から無視可能性を導く証明です。

| 方式と詳細 | `Foundation.Isogeny.` に続く名前 | 主な結果 | 方式ごとの前提 |
|---|---|---|---|
| [CRS](crs.md) | `CRS` | 通常曲線での鍵一致、受動識別、DKS パラメータ | 類群と曲線の対応、IWD と CGA-DDH |
| [CSIDH](csidh.md) | `CSIDH` | 鍵一致、受動鍵識別、512 の法と次数 | 幾何学的対応、群作用 DDH、短い秘密の分布 |
| [CTIDH](ctidh.md) | `CTIDH` | 二重棄却、11 バッチ、逐次実行と公開記録付きの受動識別 | 幾何学的対応、成功時計の法則、公開曲線の擬似ランダム性、群作用 DDH |
| [OSIDH](osidh.md) | `OSIDH` | 降下鎖と公開ラダーの更新、受動識別 | 局所の交点条件、向き付き群作用の判定仮定 |
| [SeaSign](seasign.md) | `SeaSign` | 棄却確率、棄却したハッシュの記録、古典 ROM EUF-CMA | 原論文の Problem 2 と幾何学的対応 |
| [CSI-FiSh](csifish.md) | `CSIFish` | simple 版と Merkle 版の古典 ROM EUF-CMA | twisted MT-GAIP、Merkle 版では衝突耐性 |
| [CGL](cgl.md) | `CGL` | 次数 2 の歩道とハッシュの対応、衝突確率の等式 | 同じ両端を結ぶ異なる非後戻り歩道についての仮定 |
| [Theta-CGL](theta-cgl.md) | `ThetaCGL` | 次元 1、次数 2 と 4 の遷移、衝突確率の帰着 | 根の規約とグラフ仮定、例外項 |
| [CSIDH-ECIES-KEM](hashed.md) | `ECIES`、`GAHEG` | 不正係数の拒否、鍵一致、量子 ROM IND-CCA | 対応する秘密分布での判定オラクル付き計算仮定 |
| [GA-HEG-KC](hashed.md) | `Confirmation` | 鍵確認、タグ変更の拒否、二つの量子 ROM での IND-CCA | 量子判定オラクル付き計算仮定 |
| [GA-Twin-HEG](hashed.md) | `Twin` | ベクトル公開鍵での鍵一致と量子 ROM IND-CCA | 先頭の鍵に対する量子判定オラクル付き計算仮定 |
| [GA-HDH](hashed.md) | `GAHDH` | 鍵一致、参加者の区分を固定した複数利用者の量子 ROM 鍵識別 | 両側の判定オラクル付き計算仮定 |
| [GA-Twin-HDH](hashed.md) | `TwinDH` | 共有行列、固定した利用者集合での同時鍵識別 | 先頭の鍵に対する両側の判定オラクル付き計算仮定 |

**歴史的な方式** の [SIDH と SIKE](sidh.md) は機能的正当性のみを扱います。[公式仕様の警告](https://sike.org/files/SIDH-spec.pdf#page=4) に従い、実用には使用しないでください。

[SQIsign](sqisign.md) の入口は `Foundation.SQIsign` です。[算術と接続する追加モジュール](sqisign-arithmetic.md) は `Foundation.Isogeny.SQIsign` です。
[署名と公開鍵のバイト列](sqisign-wire.md) とハッシュ入力を通した正当性は `SQIsign.Arithmetic.verify_bytes` です。
[ヒント発行と基底の復元](sqisign-hints.md) は `SQIsign.Hints.correct`、古典 ROM の分布評価を含む定理は `SQIsign.Wire.walk_bound` です。
[SIKE の公開定数](sike-public.md) の検証には `Foundation.Isogeny.SIKE.Public` を使います。
監査対象は [Lean の公理照会](isogeny-axioms.lean) と [宣言一覧](axiom-audit-targets.txt) で管理します。
暗号学的仮定は定理の引数に現れます。Lean カーネルによる公理監査だけからその仮定の成立は導けません。
また固定したパラメータの有限上界を、具体的なビット安全性や実装のサイドチャネル耐性と同一視できません。
