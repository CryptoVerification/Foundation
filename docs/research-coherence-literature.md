# 有限な局所図式から何を保証できるか

**結論**　配線の整合性と、個々の実装が消費する資源を別の判定として扱う。前者には可逆な比較を使える。後者は経路ごとに上界を保持し、変換が上界をどう更新するかを片方向に証明する。この区別をしない設計には、以下の短い反証がある。

## すべての比較で同一の加法的費用を保つことはできない

[有限配線の `Four`](../Foundation/Logic/Polygraph/FiniteWiringCoherence.lean) で比較可能な経路に等しい自然数費用 $c$ を割り当て、逐次合成で加算すると仮定する。任意の経路 $p$ について左単位則から $c(1)+c(p)=c(p)$ なので $c(1)=0$。右逆元則から $c(p)+c(p^{-1})=0$ となり、非負性から $c(p)=0$ である。[Lean の `invariant_additive_zero`](../Foundation/Logic/Polygraph/ResearchWiringCost.lean) に対応する。これは配線の証明経路の費用に関する制約であり、実装の実行時間や比較証拠のサイズがゼロという結論は出ない。

例えば、手続きを一度だけ実行して結果を複製する実装と同じ手続きを二度実行する実装では、出力の一部が同じでも履歴が異なり得る。[共有状態の例](../Foundation/Examples/MixedCircuitSharedState.lean) の `copy_once_run` と `execute_twice_run` がこの違いを扱う。実行回数、状態の更新、履歴をどこまで観測するかを先に固定する必要がある。

## 原典と実装の照合

照合対象はコミット `f52f805` の既存宣言と今回の研究用モジュール。以下は選択した原典の該当箇所に限った調査で、未発表性や研究の優先権は判定していない。

| 既知の結果 | Foundation に適用する際の論点 |
|---|---|
| [Mimram, Rewriting techniques for relative coherence](https://arxiv.org/pdf/2402.18170#page=34) 補題5.19・命題5.21。指定した部分系 $W$ の臨界分岐の合流図式と停止性から、相対的な整合性を得る。 | 純粋な配線を $W$ の候補にする。混合規則を横切る際に必要な条件は別に証明する。[実際の分岐](../Foundation/Examples/MixedCircuitTensorNormalizationObstruction.lean) の `not_comparable` は旧配線体系に限る反例である。 |
| [Forest–Mimram, Rewriting in Gray categories with applications to coherence](https://arxiv.org/pdf/2109.05369#page=32) 定理3.4.5–6。Gray 表示で停止性と各臨界分岐の合流を証す生成子から整合性を得る。臨界分岐の有限性には、2・3次生成子の有限性と各3次生成子の2次の始域が空でない条件がある。 | [`Higher.coherent`](../Foundation/Logic/Polygraph/FiniteWiringCoherence.lean) は固定した正規化への比較を生成する。型・幅・境界が可変な11種類の生成形式をこの有限性定理に移すには、符号化と臨界分岐の対応が要る。 |
| [Gavazzo–Di Florio, Quantitative and Metric Rewriting](https://arxiv.org/pdf/2206.13610#page=61) 補題9・定理3。左線形・停止・balanced の条件を課した次数付き項書換えで、臨界対の局所合流から定量的合流を得る。 | [`Trace.run` と `asymptotic`](../Foundation/Crypto/Logic/Polygraph/ResearchBudget.lean) は与えられた列に沿って予算を運ぶ。別々の列の合流や、複製規則が原典の仮定を満たすかは別の問題である。 |
| [Broadbent–Karvonen, Categorical composable cryptography](https://arxiv.org/pdf/2208.13232#page=22) 補題5.8。指定の攻撃モデルで逐次・並列合成の安全性誤差を加算する。 | [`Cell4.sound`](../Foundation/Crypto/Logic/Polygraph/GeneralApproximateGameCoherence.lean) は確率核の距離上界と経路の損失の等式を分ける。[相関状態の `liftCell`](../Foundation/Crypto/Logic/Polygraph/GeneralCorrelatedGameFrames.lean) には両経路の `Compatible` が要る。原典と同じ安全性述語とは限らない。 |
| [Petcher–Morrisett, The Foundational Cryptography Framework](https://arxiv.org/pdf/1410.3735#page=5) §3.7・Listing 24。オラクルの単価を引数にした最悪費用を扱い、Gallina 関数には費用の公理を置く。 | [`Model.runWitnesses_emitted`](../Foundation/Crypto/Bounds.lean) は実行証拠の出力と生成コードを結ぶ。変更前後のプログラムの両方に対し、同じ機械モデル上で局所の費用不等式を導出する作業が残る。 |
| [Flatt ほか, Small Proofs from Congruence Closure](https://ztatlock.net/pubs/2022-fmcad-smallproofs/2022-fmcad-smallproofs.pdf#page=3) §III・定義4。再利用する等式を重複計上しない有向非巡回グラフ（DAG）の尺度を定める。 | この尺度は合同閉包の証明用である。提案する比較実験では規則名だけで共有せず、型・境界・必要条件・予算・子の参照を含む同一の証拠に共有を許す。 |

## 検証可能な仮説

**配線と実行の接続**　純粋配線の正規化を、状態を変える処理の前後に限って許す部分言語から始める。各書換えについて、状態の対応を維持し、同じ入力分布での比較誤差 $e$ と選んだ資源 $t$ に対し、更新後の値がそれぞれ $k e+\delta$、$k t+b$ 以下になることを示す。共通の $k$ は両増幅率の上界とする。この型の局所証拠が生成できれば、列の合成には `Trace.run` を適用できる。

残る仮説は、**入力の二経路だけから、限られた局所規則を使って比較列と各段の証拠を生成できる**こと。検証時は任意の端点の意味論的比較を直接受け取れる `Cell4.generator` を生成器の公開入力から外す。既知の規則に対する局所証明内での使用に限定する。途中の必要条件が復元できない例、または比較を生成できないことを示す不変量が一つあれば、当該範囲の仮説は棄却する。列が得られても `asymptotic` の多項式条件は別に検査する。毎段 $k=2$ なら初期負荷1の漸化式 $w'=2w+1$ は $d$ 段後に $2^{d+1}-1$ になる。

## 共有を許す比較実験の設計

1. **比較の検算**　[通常の導出への変換](../Foundation/Crypto/Logic/Polygraph/GameProofOrdinaryErasure.lean) の `toDerivation_compilation` により、同じセルを同じ規則木に変換した場合は共有コンパイル結果が一致する。この範囲で出力サイズに差が出れば、まず測定方法を点検する。これは近似比較や混合体系全体についての一致定理ではない。
2. **共通課題**　独立な二枝の処理順の交換を、通常の共有導出、直接の高次交換、正規化経由の高次比較で同じ仮定・同じ観測・同じ結論から解く。通常の導出にも交換補題と帰納法を認める。高次証拠そのものを要求する実験は別枠にし、共通の意味論的結論だけを求める実験と分ける。[分岐の交換](../Foundation/Logic/Polygraph/ResearchWiringCost.lean) の `interchange_profile` は後二者の規則出現数を比較する。通常の共有導出への優位性はこの式からは出ない。
3. **境界を含む費用**　深さを 0、1、2、4、8、16、32 と増やし、各方式に同じ部分項共有を許す。[`boundary_steps`](../Foundation/Logic/Polygraph/FiniteWiringCoherenceBoundary.lean) は単一の生成子の片側の境界が深さ $d$ で $4d+3$ ステップとなる例を与える。規則の出現数、共有後の節点・辺数、境界と補題を含む直列化バイト数、生成時間、検査時間、最大メモリを別々に記録する。共通補題を一度だけ課金した総額と、再利用時の増分を併記する。
4. **判定**　同じ Lean 版、同じ依存先、同じ実行環境で順序を入れ替え各条件を少なくとも5回測る。中央値と範囲、失敗・タイムアウトを公表する。負の対照には `unrestricted_exchange_false` が示す共有状態の例を使う。誤って交換を認めた方式は速度比較から除外する。速度や証拠サイズに関する優位性は実測前の仮説に留まる。
