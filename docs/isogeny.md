# 同種写像暗号の形式検証

`import Foundation.Isogeny` で以下の方式をまとめて使えます。個別の方式だけを読み込む場合は表の入口を使います。
正当性は秘密値や固定したハッシュ関数を任意に選んだときの等式です。安全性の定理はゲーム間の確率の比較と、
明示した計算仮定から無視可能性を導く証明です。

| 方式と詳細 | `Foundation.Isogeny.` に続く名前 | 主な結果 | 方式ごとの前提 |
|---|---|---|---|
| [CSIDH](csidh.md) | `CSIDH` | 鍵一致、受動鍵識別、512 の法と次数 | 幾何学的対応、群作用 DDH、短い秘密の分布 |
| [CSI-FiSh](csifish.md) | `CSIFish` | simple 版と Merkle 版の古典 ROM EUF-CMA | twisted MT-GAIP、Merkle 版では衝突耐性 |
| [CGL](cgl.md) | `CGL` | 次数 2 の歩道とハッシュの対応、衝突確率の等式 | 同じ両端を結ぶ異なる非後戻り歩道についての仮定 |
| [CSIDH-ECIES-KEM](hashed.md) | `ECIES`、`GAHEG` | 不正係数の拒否、鍵一致、量子 ROM IND-CCA | 対応する秘密分布での判定オラクル付き計算仮定 |
| [GA-HDH](hashed.md) | `GAHDH` | 鍵一致、参加者の区分を固定した複数利用者の量子 ROM 鍵識別 | 両側の判定オラクル付き計算仮定 |

[SQIsign](sqisign.md) の入口は `Foundation.SQIsign` です。
監査対象は [Lean の公理照会](isogeny-axioms.lean) と [宣言一覧](axiom-audit-targets.txt) で管理します。
暗号学的仮定は定理の引数に現れます。Lean カーネルによる公理監査だけからその仮定の成立は導けません。
また固定したパラメータの有限上界を、具体的なビット安全性や実装のサイドチャネル耐性と同一視できません。
