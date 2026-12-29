# 群作用に基づく鍵カプセル化と非対話鍵交換

[Duman らの原論文の図3・図4](https://eprint.iacr.org/2022/1230) にある GA-HEG と GA-HDH が対象です。
[論文の公開版](https://casa.rub.de/fileadmin/img/2_Forschung/2.1_Publikationen_PDFs/2022_Group_Action_Key_Encapsulation_and_Non-Interactive_Key_Exchange_in_the_QROM_Publication_ClusterofExcellence_CASA_Bochum.pdf#page=10)
に記載されたハッシュ入力と鍵の順序を、型付きの組で表します。
このライブラリでは測定する問い合わせを一つ選ぶ証明を使います。論文のタイトな損失係数は主張しません。

## CSIDH-ECIES-KEM

`import Foundation.Isogeny.ECIES` で [一般の群作用版](../Foundation/Isogeny/GAHEG/Protocol.lean) と
[係数の検証を含む版](../Foundation/Isogeny/ECIES.lean) を読み込めます。

- `GAHEG.correct` は、任意の可換群作用で、送信側が公開鍵に作用させて得る曲線と
  受信側が暗号文に作用させて得る曲線の一致から鍵一致を証明します。ハッシュには暗号文自体も含めます。
- `ECIES.correct` と `ECIES.invalid` は符号付きベクトルの歩道に対する鍵一致と検証失敗の必要十分条件です。
  `ECIES.answer` と `ECIES.distinct` はチャレンジ暗号文の拒否と別の符号化での再提出の排除を扱います。
- `ECIES.level512` では公開法と素数次数が検証された CSIDH-512 を使い、秘密と一時乱数を
  それぞれ 74 次元のベクトルから独立に一様抽出します。実際の類分布のまま上界を与えます。
  [幾何学的対応](csidh.md) を仮定します。
- `GAHEG.ind_cca` と `ECIES.bound` は有限上界、`GAHEG.secure` と `ECIES.secure` は漸近定理です。
  二つの公開点と一方の固定秘密に対応する判定述語を使う計算仮定に帰着します。

## GA-Twin-HEG

[図12 の方式](https://eprint.iacr.org/2022/1230) は一つの一時秘密で、公開鍵に含まれるすべての点に作用します。
`import Foundation.Isogeny.Twin` で利用できます。`Twin.correct` と `Twin.answer` は鍵一致と復号応答を証明します。
`Twin.visits` は、先頭の鍵から独立に選んだ残りの秘密を手元で再現し、全成分の整合性を確かめてから
先頭だけを残すことで、GA-HEG と同じ実験の成功確率への等式を導きます。

`Twin.ind_cca` と `Twin.secure` は、量子判定述語を使える強い仮定での有限上界と漸近定理です。
残りの鍵の同時分布は任意で、鍵数は計算量の許容条件に影響します。原論文の通常の GA-CDH のみを使う定理 6 への強化は含みません。

## GA-HDH

`import Foundation.Isogeny.GAHDH` で [複数利用者のゲーム](../Foundation/Isogeny/GAHDH/Game.lean) を使います。

`GAHDH.correct` は ID 順に対応する公開鍵も並べ直すことを含めて鍵一致を示します。
事前に定めた相異なる ID のうち、正直な参加者の公開鍵と各組のテスト鍵を一括して渡します。
テスト鍵は組ごとに固定し、順序を変えても同じ値を使います。
不正な参加者は要求ごとに任意の公開鍵を指定し、正直な参加者との共有鍵を問い合わせられます。
正直な ID と不正な ID の区分を実行中に決める完全な適応的登録ゲームへの拡張は含みません。

`GAHDH.pair_eq` は一組のテスト入力に対する測定確率を、対応する二人の公開鍵と両側の判定述語だけを
受け取る実験の成功確率に一致させます。残りの参加者の鍵は独立に標本化します。
`GAHDH.reduction` はこの確率を全組について合計し、`GAHDH.multi` と `GAHDH.secure` で
多項式人数の同時安全性を導きます。異なる組の実共有値が独立であるとの仮定は使いません。

## GA-HEG-KC

[図10 の鍵確認版](https://eprint.iacr.org/2022/1230) には、共有鍵用の H とタグ用の T の
二つの独立な量子ランダムオラクルがあります。`import Foundation.Isogeny.Confirmation` で利用できます。

* `Confirmation.correct` と `altered` は正しい復号とタグ変更時の拒否を証明します。
  `response` ではチャレンジ暗号文との一致を点とタグの組で検査します。
* [二つのオラクルを呼ぶプログラム](../Foundation/Isogeny/Confirmation/TwoOracles.lean) は、
  両方の呼出しを重ね合わせで行えます。古典的な復号要求は途中の測定結果にも依存できます。
* `Confirmation.visits` はタグ表と鍵表を順に交換して、テスト入力に対する問い合わせの重みを
  決定述語にアクセスできる独立の実験の成功確率と結び付けます。
  `Confirmation.ind_cca` と `Confirmation.secure` が有限上界と無視可能性の定理です。

ここでは判定述語を量子問い合わせに使える強い仮定を採用します。原論文の定理 4 と仮定や係数が異なります。
下の q は H への問い合わせ数です。T への問い合わせ数は帰着プログラムの許容条件に影響します。
`Isogeny.Hashed.Game.zero_queries` により、H を一度も呼ばなければ、T の利用や許可された復号要求があっても
識別優位性は計算仮定なしに 0 です。

## GA-Twin-HDH

[図13 の非対話鍵交換](https://eprint.iacr.org/2022/1230) は、各利用者の鍵をベクトルに拡張し、
すべての組合せの共有点を行列としてハッシュします。`import Foundation.Isogeny.TwinDH` で使えます。

- [共有行列](../Foundation/Isogeny/TwinDH/Protocol.lean) の行側を小さい ID と定めます。
  `TwinDH.agree` と `TwinDH.correct` は転置を含む入力全体と鍵の一致を証明します。
- `TwinDH.exact_route` は不正な相手が提出した任意の鍵ベクトルに対する応答を扱います。
  真のテスト鍵はすべての正直な組で同時に与えます。参加者区分は固定します。
- `TwinDH.project_le` は行列全体の正しい入力を測定する確率を、
  先頭同士の共有点を含む入力を得る確率で抑えます。`GAHDH.isolate_eq` で二者の実験に移し、
  `TwinDH.bound` と `TwinDH.secure` が有限上界と漸近的安全性を与えます。

原論文の定理 7 より強い両側の判定オラクル付き仮定を使います。
各人の先頭以外の秘密は、全員の先頭の秘密と独立な任意の同時分布から選べます。

## 量子ランダムオラクルの共通証明

量子ハッシュ問い合わせが各経路で最大 q 回、古典的な復号・共有鍵要求は適応的とします。
攻撃者が 1 を返す確率の実ゲームと理想ゲームでの絶対差を Δ とします。
理想ゲームで、秘密のテスト入力を各問い合わせの直前に測定する確率の合計を w とします。
正の整数 m と $2q \le m\varepsilon$ を満たす ε について、次が成立します。

$$
\Delta \le \varepsilon + 2(m+2q)w.
$$

1. [表の交換](../Foundation/Isogeny/Hashed/Swap.lean) はテスト入力と独立な表の入れ替えが対合であることを示します。
2. [量子問い合わせの評価](../Foundation/QROM/Hiding.lean) は振幅の二乗の重み付き不等式を使います。
   古典応答がテスト入力の変更に影響されないことを各方式で示します。
3. [測定の分布](../Foundation/QROM/Visits.lean) は q+1 個から選ぶ位置が終了後なら失敗を返します。
   [判定述語を使う実験](../Foundation/Isogeny/Hashed/Simulation.lean) で、
   w は測定の成功確率に q+1 を掛けた値と一致します。
4. [漸近評価](../Foundation/Isogeny/Hashed/Estimate.lean) では求める逆多項式ごとに m を選びます。

シミュレーションは有限なランダム関数と判定述語の合成です。許容される探索クラスにこの実験が含まれること、
該当する成功確率が無視可能であることは計算仮定の適用条件です。
一様な量子回路へのコンパイル、ゲート数、ハッシュのバイト符号化、実装の定数時間性は検証範囲外です。
