# 暗号の証明を圏論で読む

このライブラリでは、仮定から結論への**証明**、公開パラメータと攻撃者を変換する**帰着**、乱択を伴う**実行**をそれぞれ射として扱う。向きと等しさは層ごとに異なる。たとえば帰着が $X\to Y$ なら、$X$ の攻撃者を $Y$ の攻撃者へ送り、$Y$ の安全性を $X$ へ引き戻す。ここを逆にすると、導出できる主張が変わる。

基準は [PR #17](https://github.com/CryptoVerification/Foundation/pull/17) を取り込んだ [`623071d`](https://github.com/CryptoVerification/Foundation/commit/623071dd6934dd4f64ac97b4939988f69cf67bf1) である。直前の `0501570` から `Foundation/` 以下に Lean ファイルが676本加わった。一般のポリグラフに90本、暗号のポリグラフに125本、例に170本が含まれる。特に重要な変更は、推論図を商にした文脈の圏がすでにあることと、ゲームの間に相関を保持したまま適用できる比較が加わったことである。ここではその [`Polygraph.Cell`](../Foundation/Logic/Polygraph/Cell.lean) と [圏構造](../Foundation/Logic/Polygraph/Category.lean) を共通の構文に使う。

マージ直前の [`8bb2afc`](https://github.com/CryptoVerification/Foundation/commit/8bb2afc8d92b4da78de8f69df5113148e3d0401d) では、近似的な復元の比較を一般の離散状態へ広げた。続く [`c27df78`](https://github.com/CryptoVerification/Foundation/commit/c27df78be0291da6e49ff6d95139339e0b66c036) では、並列合成と相関のある追加状態を扱う比較を加えた。これを受けて、ここでは一般の離散分布のまま、比較が可能であることを観測確率の差と損失の等しさで特徴づける。[第5節](#5-ゲームの等しさと近似)で、無限の台を持つ例まで確認する。

## 何をどの射で表すか

| 対象と射 | 合成の意味 | 等しさの基準 |
|---|---|---|
| 文脈 $Γ\to Δ$ | $Δ$ の各出力に、$Γ$ の仮定からの証明を与える。合成は同時代入 | 全出力の形式的な証明木が同じ |
| 型 $X\to Y$ とその上の述語 | $Y$ 上の述語を $X$ へ引き戻す | 各入力で同値 |
| 目標 $X\to Y$ | 公開入力と攻撃者を順に変換する。損失は逆向きに作用 | 変換と損失を含む射の等しさ |
| 確率的な状態空間 $X\to Y$ | $x$ から $y$ を抽出し、その値に応じて続行する | 全入力で出力分布が一致 |
| 観測付きゲーム $G\to H$ | 実在する経路が与える確率核を合成し、割り当てた損失を加える | 全入力での確率核と損失が一致 |
| 条件付きの証明計画 $a\to b$ | 条件を満たした計画を連結する | 内部の条件まで満たす比較セルが存在 |

最初に [`Crypto.Representation`](../Foundation/Crypto/Representation.lean) の `naturalEquiv`、[`Security.Category`](../Foundation/Crypto/Semantics/Security/Category.lean) の `secure_pull`、[`GameMetric`](../Foundation/Crypto/Logic/Polygraph/GameMetric.lean) の `approx_iff_observers` を読むと、構文、論理、確率の境界を確認できる。

## 1. 述語の引き戻しと安全性の量化

型 $X$ の上の述語を $P(X)=(X\to\mathrm{Prop},\leq)$ と置く。順序は各点での含意である。写像 $f:X\to Y$ の引き戻し $f^*Q=Q\circ f$ は反変に合成し、両側に随伴を持つ。

$$
\begin{aligned}
(\exists_f A)(y)&\iff\exists x,\ f(x)=y\land A(x),\\
(\forall_f A)(y)&\iff\forall x,\ f(x)=y\Rightarrow A(x),\\
\exists_f A\le B&\iff A\le f^*B,\qquad
f^*B\le A\iff B\le\forall_f A.
\end{aligned}
$$

[Lawvere の随伴による量化](https://tac.mta.ca/tac/reprints/articles/16/tr16abs.html) と [Seely の代入条件](https://www.math.mcgill.ca/rags/ZML/ZML.PDF) を、型上の具体的なハイパードクトリンに特殊化した。[`Predicate`](../Foundation/Logic/Predicate.lean) は順序に関する随伴、含意、フロベニウス相互律、対角写像による等号を与える。[`PredicateFunctor`](../Foundation/Logic/PredicateFunctor.lean) は `Pred.indexed : (Type u)ᵒᵖ ⥤ PartOrd`、二つの随伴、引き戻し正方形で量化と代入が交換する Beck–Chevalley 条件を与える。異なる宇宙に属する型の間でも、個々の順序写像に関する定理を使える。

公開入力の族を $F$、その上で型の決まる攻撃者の族を $A$、許可条件を $C$、優位性の数列を $v$ と書く。$π:(\sum_F A(F))\to F$ を第一射影とすると、判定は次の一つの式で表せる。

$$
J_Q=\forall_\pi(C\Rightarrow v^*Q),\qquad
J_Q(F)\iff\forall A,\ C(F,A)\Rightarrow Q(v(F,A)).
$$

- $Q(v)=\mathrm{Negligible}(v)$ なら `SecureOnWithin` になる。各攻撃者ごとに漸近的な証明を与えればよい。
- $Q(v)=(v\le\varepsilon)$ なら `BoundedByOnWithin` になる。ここで $\varepsilon$ はあらかじめ与えた具体的な上界である。

[`AdversaryClass.judgment`](../Foundation/Crypto/Semantics/Security/Bound.lean) が両者の本体であり、[`Problem.secure_eq_forall`](../Foundation/Crypto/Semantics/Security/Category.lean) が射影による表示を証明する。攻撃者ごとの無視可能性から、全攻撃者に一様な無視可能関数を取り出す操作はない。多項式個の項を足す議論では [一様な上界の条件](../Foundation/Crypto/Meta/General/UniformHybrid.lean) を個別に調べる必要がある。

### 帰着が与える含意

[定量的な目標の圏](../Foundation/Crypto/Semantics/Security/Quantitative.lean) では、射 $r:X\to Y$ が公開入力を $r_F$、攻撃者を $r_A$ で送り、$Y$ の上界を $L_r$ で $X$ の上界へ変換する。`familyProjection` の自然性によって、変換された攻撃者は変換後の公開入力の上にいる。損失は $L_{s\circ r}=L_r\circ L_s$ を満たす。相互帰着 `Equivalent` が意味するのは両方向の射の存在までで、合成が恒等射になるという条件は含まれない。

許可条件を保ち、無視可能性を保存する損失を持つ射について [`Problem.secure_pull`](../Foundation/Crypto/Semantics/Security/Category.lean) は $r_F^*\mathrm{Secure}_Y\le\mathrm{Secure}_X$ を与える。具体的な上界だけを扱う場合は、無視可能性の条件を追加せず、[`Reduction.boundedOnWithin`](../Foundation/Crypto/Semantics/Security/Reduction.lean) を使える。二つの前提を使う [`transport₂`](../Foundation/Crypto/Semantics/Security/Bound.lean) は、同じ攻撃者から作った二つの引き戻しを連言で結ぶ。二つの分布の独立性は要らない。

[実行証明の細分化](../Foundation/Crypto/Logic/General/ExecutionRefinement.lean) では、証拠を忘れる操作に沿った存在量化で許可条件を記述する。証拠を捨てた後の意味論的な許可と、与えられたコードがその条件を実現するという証明はそれぞれ追跡する。

## 2. 証明図、カット、解釈

[ポリグラフの推論層](polygraphic-security.md) で文脈は位置付きの有限列である。同じ仮定を二か所に置くことも、一か所を二回使うこともできる。`Γ ⟶ Δ` は各 $i:\mathrm{Fin}(|Δ|)$ について $Γ$ から $Δ_i$ を導く木を持つ。これが `Forest Γ Δ` であり、木の組が一致する図を同一視したものが `Cell` である。

[`Derivation.arrowEquiv`](../Foundation/Logic/Category.lean) は一出力の射と導出を往復する。$d:Γ\vdash A$ と、各仮定に代入する $σ:Δ\to Γ$ に対して

$$
\mathrm{arrow}(d[σ])=σ\mathbin{\gg}\mathrm{arrow}(d),\qquad
\llbracket d[σ]\rrbracket_M=\llbracket d\rrbracket_M\circ\llbracket σ\rrbracket_M .
$$

Lean での左から右への合成は `≫` である。`cutRule` は生成規則への代入、`Model.semantics` は環境上で作用する関手、`Translation.contexts` は規則の展開を行う関手である。`Translation.semantics_square` により、展開してから評価した結果は、解釈を引き戻してから評価した結果と一致する。`Model.termInitial` は空の文脈から作る項モデルの始対象性を与える。

[`Products`](../Foundation/Logic/Products.lean) は空文脈の終対象性、連結による二項積、各座標への射影が示す有限積を証明する。[`Cartesian`](../Foundation/Logic/Cartesian.lean) では、PR #17 の横合成がこの直積の射であることと、モデルによる積の保存を確認できる。これは [有限積を用いる代数的理論の解釈](https://awodey.github.io/typetheory/notes/catlog2024.pdf) に対応する。形式的な規則の適用順を忘れて、結論の真偽だけで図を同一視することはない。

### モデルを関手から、証明を自然変換から復元する

ここには二つの異なる復元がある。まず [`Model.productEquivalence`](../Foundation/Logic/ModelEquivalence.lean) は、型に値を取る規則のモデルの圏と、文脈の圏から同じ宇宙の型への有限積を保つ関手の充満部分圏の同値を与える。関手 $F$ から一つの判定 $A$ の解釈を $F([A])$ として読み、規則の前提を積の同型でまとめてから、生成射の像を適用する。`ProductModels.reconstruction` は、この手順で得たモデルの評価関手と $F$ との自然同型である。`Model.liftedIso` によって、命題に値を取る安全性モデルも各判定を `PLift` で持ち上げて扱える。

次に文脈 $Γ$ を固定し、モデル $M$ にその環境を対応させる関手 $E_Γ(M)=\prod_i M(Γ_i)$ を考える。[`Context.representation`](../Foundation/Logic/Representation.lean) が次の全単射を与える。

$$
\mathrm{Hom}(Γ,Δ)\ \cong\ \mathrm{Nat}(E_Γ,E_Δ).
$$

順方向は図の評価である。逆方向は自然変換を、$Γ$ 上の自由な項モデルと、各位置で仮定そのものを返す環境に一度適用する。結果が各出力の証明木であり、自然性によって任意のモデルでの評価が元の変換に一致する。`Context.recover_comp` は自然変換の合成をカットへ戻す。

暗号に特殊化した [`Crypto.naturalEquiv`](../Foundation/Crypto/Representation.lean) は解釈された証明木 `General.Tree` とこの自然変換を直接往復する。`natural_plan`、`natural_loss`、`natural_witnesses` は逆変換したときにもコンパイル計画、損失式、実行証拠を保つことを確認する。`derivable_iff_all_models` は、この規則の自由な項モデルを含む全ての有限積を保つ解釈を量化する。ある特定の安全性実験が真であることだけから、登録済みの導出が得られるという意味にはならない。

### 証明の構文と実行の対応

[`Crypto.treeEquiv`](../Foundation/Crypto/Category.lean) は、登録済みの言語と公開入力を固定したとき、機械の種類を明示する `General.Tree` と一出力の射の間の全単射を与える。

| 保存したいもの | 確認する定理 |
|---|---|
| 代入と合成の順序 | `treeEquiv_cut` |
| 仮定の位置、出現順、重複を含むコンパイル計画 | `treeEquiv_plan`、`programs_run` |
| 指定した証明木から計算する損失式 | `treeEquiv_loss` |
| 指定した入力の実行証拠を変換した結果 | `treeEquiv_witnesses` |
| 正規化後のコードと全ての実行証拠 | `Tree.normalize_paths`、`Tree.normalize_witnesses`、`Crypto.Model.normalized_emitted` |

`proof_iff` は、指定した署名の下で、証明を表す射が存在することと型付きの木が存在することを同値にする。この同値は登録された規則に対するものだ。実行計画だけでは元の規則や損失を区別できない場合があるので、損失と実行証拠は与えた射の各成分を解釈して計算する。

[`Tree.sound`](../Foundation/Crypto/Quote.lean) は型付きの木を構文に戻し、[安全性モデル](../Foundation/Crypto/Model.lean) に送る。`Crypto.Model.map_secure` は文脈の全成分の安全性を射に沿って運ぶ。次の一経路の場合には、選ばれた仮定の安全性だけで足りる。

### 共有された証明の復元

[共有コンパイラの正当性](../Foundation/Logic/SharedCategory.lean) は、空文脈から一つの結論を導く場合を扱う。`Certificate.unique_derivation` は、検査が通った証明書を展開すると一意な導出を得ることを示す。`compile_closed_correct` は、同じ部分証明を共有するかどうかによらずコンパイルが成功し、元の木に戻ることを示す。`Accepted.quotientEquiv` は、展開結果が等しい証明書を同一視した商と文脈の圏の射を対応させる。受理済みの証明書の評価とカットもこの対応を保つ。

たとえば `Repeated.different_sizes` では、同じ前提を二回使う規則を記録するために、共有すれば2行、毎回書けば3行を使う。どちらも展開後の木には3節点がある。記録を圧縮しても、仮定を何回使ったかという情報は残る。

### 出力が一つの証明と登録された帰着経路

結論が一つの証明でも、二前提規則で二つのコードを出力する場合がある。ここで数えるのは、[コンパイル計画](../Foundation/Crypto/Plan.lean) に現れる仮定の使用回数である。同じ位置を二度使えば出力も二つになる。

[`General.Registered.single_iff_path`](../Foundation/Crypto/Meta/General/RegisteredPaths.lean) は、署名を固定し、公開入力に実際の族 $F$ を使うとき、次の二条件が同値であることを示す。

- 文脈 $Γ$ から $X(F)$ を導く射があり、そのコンパイル計画に経路がちょうど一本ある。
- ある位置 $i$ について、$X$ から $Γ_i$ の目標まで登録済みの単項帰着の経路があり、$F$ の像が $Γ_i$ に指定した族と等しい。

各枝に少なくとも一つの仮定があるので、一本の経路上に二前提規則は現れない。逆向きには [mathlib の経路圏](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/PathCategory/Basic.html) の辺を順にたどって式を組み立てる。`path_reify` は組み直した式の経路が元と等しいことを保証する。恒等射と括弧を除き、辺の順序と重複は残る。

`programs` は経路を型付きコードの変換に、`certificates` は実行証拠を運ぶ認証済み帰着に送る。`problems` と `witnesses` は後者から安全性問題と実行証拠への作用を取り出す。自然変換 `emitted` により、変換後の証拠からコードを読む結果は、入力コードを直接コンパイルした結果と一致する。

記号的な公開パラメータでも、`Crypto.Model.single_output` は、選ばれた位置、族の一致、出力コード、実行証拠、数値的損失を同じ一本の経路で説明する。`secure_of_single` はその位置の仮定から結論を導く。前提数がゼロの規則を含む場合は[終端の解釈](issue11.md)を使う。

[実行例 `registered_composite`](../Foundation/Examples/RegisteredPaths.lean) では、仮定が二つあるうちの二番目を使う。最初の操作はプログラムの末尾に停止命令を加え、次の操作はプログラム全体を停止命令一つに置き換える。この順序を逆にすると停止命令が二つ残る。証明では、二段階の導出と合成した帰着が同じ経路を持ち、出力は停止命令一つ、停止予算はどの入力長でも1になることを確認する。

## 3. コードと実行証拠を保つ

文脈の射 $Γ\to Δ$ を [`Crypto.compile`](../Foundation/Crypto/Compile.lean) に送ると、出力位置ごとのコンパイル計画になる。コードを与えて実行するときの向きは逆になる。結論の攻撃者を受け取り、その証明で使用した各仮定に対するコードを順に返すからである。

$$
\mathrm{Context}^{op}\longrightarrow
\mathrm{PlanContext}^{op}\longrightarrow\mathrm{Kl}(\mathrm{List}).
$$

[`Plan.emit_substitute`](../Foundation/Crypto/PlanCategory.lean) が右端の合成を `List.flatMap` と同定する。位置 $i$ を二回使えば結果にも二回現れる。コードの型は位置に依存するので、各出力を依存対で持つ。

[`CompilerCategory`](../Foundation/Crypto/Meta/General/CompilerCategory.lean) と [`ComparisonCategory`](../Foundation/Crypto/Meta/General/ComparisonCategory.lean) は、どこまで情報を保持するかを明示する。

| 圏 | 射に含める情報 | 主な用途 |
|---|---|---|
| `MachineIndex` | 型の合う基本コンパイラの列 | 結合の括弧と恒等操作を正規化しても実行結果が同じ |
| `ExecutionObject` | コンパイラ、攻撃者変換、実行証拠の変換 | 二分岐の片側だけを扱える。片側だけで優位性を抑えられるとは仮定しない |
| `CertifiedObject` | 上記に損失、優位性の不等式、無視可能性の保存を加えたもの | 実行の証拠と安全性を同時に運ぶ |
| `QuantitativeObject` | 実装を持つ公開入力、証拠付きの実験、プログラム、損失への作用 | 具体的な上界の比較。既存の比較関係と同じ `Type 0` の範囲 |

`ExecutionObject.emitted` の自然性は、証拠を変換してからコードを読む場合と、先にコードを読みコンパイラを走らせる場合の一致を表す。[多段の実行](../Foundation/Crypto/Meta/General/CertifiedPipeline.lean) では、各段階の証拠を射に送り、合成後のコードにこの自然性を使う。各実行機械の時間単位、停止、入出力の実現、計算量の証明はその機械の証明書から来る。異なる機械で一ステップの費用が等しいという仮定は置かない。

`QuantitativeReduction.arrow_eq_iff` は PR の `QuantitativeComparison` を、`CertifiedReduction.observed_eq_iff` は `CertifiedComparison` を観測した射の等しさとして特徴づける。`CertifiedObject.observe` で認証済みの実装からこの比較へ移れる。観測だけからコンパイラの構文の一致を復元する規則は設けていない。

[`RefinementCategory`](../Foundation/Crypto/Meta/General/RefinementCategory.lean) は、実際に実行可能な入力上の含意で資源条件を前順序にし、条件ごとの認証済み対象を関手 `Condition.refinements` にまとめる。条件を忘れる操作は自然変換である。`Condition.refine_square` は、帰着が追加条件を保つ証明を与えたとき、帰着の前と後のどちらで条件を忘れても、コンパイラ列と実行証拠の変換が一致することを示す。

## 4. 確率核と三つの述語変換

[`Kernel X Y`](../Foundation/Probability/Kernel.lean) は `X → PMF Y` である。[`Stoch`](../Foundation/Probability/Category.lean) の対象 `Stoch.of X` は標本空間 `X` を持ち、`Stoch.of X ⟶ Stoch.of Y` は `Kernel X Y` である。合成は [`PMF.bind`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/ProbabilityMassFunction/Monad.html) に計算される。離散分布は高々可算の台を持つ。型自体は有限でも可算でもよいし、それより大きくてもよい。`uniform` による一様抽出には有限性と非空性が必要である。

`Stoch.kleisliCatEquivalence` は mathlib の [`KleisliCat PMF`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Category/KleisliCat.html) との圏同値である。順方向は対象から標本空間を取り出し、逆方向は `Stoch.of` で対象を作る。射はいずれの方向にも同じ確率核を使う。`Stoch.kleisliEquivalence` でモナドの圏論的な Kleisli 構成へも移れる。

[`Markov`](../Foundation/Probability/Markov.lean) では独立な二つの抽出をテンソル積とし、各対象で値の複製と破棄を定め、mathlib の [`MarkovCategory`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/MarkovCategory/Basic.html) を構成した。[Fritz の確率核の公理化](https://arxiv.org/abs/1908.07021) に沿って読むと、値の複製と乱択をもう一度実行する操作の差が明確になる。

- $f:X\to Y$ が決定的なら、$f$ の後で値を複製する場合と、入力を複製して $f$ を左右で独立に走らせる場合が一致する。`deterministic_iff` はこのモデルで逆も成り立つことを示す。
- 公平な一ビットを一度引いて複製したとき、結果は必ず等しい。二度独立に引けば $(\mathrm{false},\mathrm{true})$ も起こりうる。文脈の直積に許された複製を任意の確率的な処理と交換することはできない。

### mathlib の可測空間上の確率核との関係

[`Measurable`](../Foundation/Probability/Measurable.lean) の `Foundation.Probability.Stoch.measurable` は、各型に全ての部分集合を可測とする構造を入れ、離散分布を測度へ送る。標的は mathlib の [`_root_.Stoch`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/Category/Stoch.html) である。二つの名前が同時に見えるファイルでは `Foundation.Probability.Stoch` と明示するとよい。

- この関手は任意の入出力型で忠実である。測度として等しければ全ての一点集合の質量が一致する。
- `homEquiv` は**出力型が可算な場合**の射の全単射である。入力型の可算性は必要ない。
- `measure_test` と `lintegral_map` は、それぞれ事象確率と非負期待値が移行の前後で一致することを与える。非可算な出力型を持つ一般の可測核を全て `PMF` で表せるという主張は含まない。

### 期待値と台

確率核 $K$ に対して、次の三つの変換はすべて反変に合成する。

| 変換 | 入力 $x$ での意味 | Lean |
|---|---|---|
| 期待値 $K^*q$ | $\sum_y K(x)(y)q(y)$ | `Kernel.wp_seq`、`Stoch.expectations` |
| 必然性 $[K]P$ | 台の全ての $y$ で $P(y)$ | `Kernel.sure_seq`、`Stoch.sure` |
| 可能性 $\langle K\rangle P$ | 台のある $y$ で $P(y)$ | `Kernel.possible_seq`、`Stoch.possible` |

`wp` は拡張非負実数値の述語に作用する。[既存の事象確率](../Foundation/Probability/Discrete.lean) は指示関数の期待値として書ける。`Kernel.wp_one` は全質量の保存を表す。部分確率、発散を含む意味論、一般の測度空間に拡張する場合は、ここで使った仮定を改めて確認する必要がある。

[`Stoch.support`](../Foundation/Probability/Predicate.lean) は確率核を到達可能性の関係に送る関手である。$S_K=\{(x,y)\mid K(x)(y)>0\}$ とし、二つの射影を $l,r$ とすれば、$[K]P=\forall_l r^*P$、$\langle K\rangle P=\exists_l r^*P$ となる。離散分布ではそれぞれ、$P$ の確率が1であること、正であることと同値になる。決定的な核では両方が通常の `Pred.pull` に戻る。

### 中間値を残すと何が分かるか

$p : X \to Y$ のあとに $f, g : Y \to Z$ を実行する。各入力 $x$ について、$p(x)$ の台にある $y$ で $f(y) = g(y)$ が成り立てば、合成した射も等しい。[`Stoch.comp_congr_of_support`](../Foundation/Probability/Category.lean) がこの向きを与える。機械の実行証明では、同じ原理を [`bind_congr_of_support` と `map_congr_of_support`](../Foundation/Probability/Discrete.lean) で使える。

中間値 $y$ をコピーして出力と一緒に残すと、逆向きも成り立つ。[`Stoch.copy_comp_eq_iff`](../Foundation/Probability/Markov.lean) は次の同値を与える。

$$
(\mathrm{id}_Y\otimes f)\circ\Delta_Y\circ p
= (\mathrm{id}_Y\otimes g)\circ\Delta_Y\circ p
\quad\Longleftrightarrow\quad
\forall x,\ \forall y\in\operatorname{supp}(p(x)),\ f(y)=g(y).
$$

例えば公平なビットを引き、そのまま返す場合と反転して返す場合を比べる。出力だけなら両方とも一様分布になる。元のビットも残すと、前者は必ず同じ値の組を返し、後者は必ず違う値の組を返す。この違いを [`flip_changes_joint`](../Foundation/Examples/Categorical.lean) で検査している。

### 完全秘匿性の例

[`InputIndependent f`](../Foundation/Probability/Secrecy.lean) はある状態 $σ:I\to Y$ が存在して、$f:X\to Y$ が入力を捨てる射 $X\to I$ と $σ$ に分解できることを表す。任意の後処理で保存される。`withReference` では参照値 $R$ と入力が相関していても、二つの初期状態で $R$ の周辺分布が同じなら処理後の $R$ と出力の結合分布が一致する。

[ワンタイムパッド](../Foundation/Symmetric/OneTimePad/Basic.lean) では固定した平文との XOR が全単射なので、一様に引いた鍵をこの全単射で送っても一様である。ここから `independent` と `perfect_secrecy` を得る。[実機版](../Foundation/Symmetric/OneTimePad/Native.lean) は `Option (List Bool)` という実際の出力について同じ分解を使う。この証明で扱うのは毎回新しい一様鍵を使う場合である。

### カップリングと関係の持ち上げ

[`Coupling p q`](../Foundation/Probability/Coupling.lean) は周辺分布の等式を備えた結合分布である。`RelLift R p q` は、あるカップリングで関係 $R$ が確率1で成立することと同値である。`RelLift.bind` は、到達可能で $R$ を満たす組についての継続の証明から合成後の関係を得る。`RelationObject` の射は左右の核とこの保存条件を持つ。両側の確率実行への射影は関手になる。[オラクルの二つの実行](../Foundation/Oracle/CoupledRun.lean) にも同じ規則を使える。この構成の背景には [Barthe ほかの確率的カップリングによる関係推論](https://arxiv.org/abs/1509.03476) がある。


[関係合成の定理](../Foundation/Probability/Relation.lean) は、共通の像を持つ二つの分布を、対応する像が一致するように結合する。[条件付き分布](../Foundation/Probability/Conditional.lean)は、質量が0のファイバーでは元の分布で全域に延長する。`Kernel.conditional_mass` と `Kernel.bind_conditional` が示すように、この選択は元の分布の復元に影響しない。

`RelLift.comp_iff` は、合成した関係で両端を結合できることと、ある中間分布を介して左右をそれぞれ結合できることの同値を与える。これによって `RelLift.functor` は関係の圏からそれ自身への忠実な関手になる。型全体の可算性や、正の質量を持つ中間値の事前指定は要らない。

## 5. ゲームの等しさと近似

[`ExperimentSyntax`](../Foundation/Crypto/Logic/Polygraph/ExperimentSyntax.lean) の `Program.state` は実験を単位対象からの射へ送る。`ExactStep.state_eq` は完全に分布を保つ変形を射の等式で証明する。指定した事象の確率だけを比較する変形には、[`ExperimentInterpretation`](../Foundation/Crypto/Logic/Polygraph/ExperimentInterpretation.lean) の統計的な上界を使う。

[`GameCategory`](../Foundation/Crypto/Logic/Polygraph/GameCategory.lean) の対象 $G$ は出力型、実験、観測事象を持つ。射 $f:G\to H$ は、実際の経路により実現される核 $K_f$ と損失 $\ell_f$ を持つ。入力の法を $\mu_G$ とすると $\mu_G K_f=\mu_H$ であり、観測事象の確率差は $\ell_f$ 以下になる。`states` はこの情報から、始点として単位対象を固定した余スライス圏 `Under (Stoch.of PUnit)` へ送る。ここでは台の外の核の値も残す。[Fritz の確率空間の圏](https://arxiv.org/pdf/1908.07021#page=76) に現れるほとんど至る所で一致する射の同一視とは、残す情報の量が異なる。

### 正確な比較

`Path.arrow_eq_iff` と `Path.quotientEquiv` により、平行な経路を PR の厳密な4胞体で商にしたものがこの圏の射に一致する。必要な条件は $K_f(x)=K_g(x)$ が**全入力**で成り立つことと $\ell_f=\ell_g$ である。逆向きの証明には、このゲーム構文が比較証明を生成子として許すことを使っている。一般のポリグラフについて任意の二経路を比較できるという結論にはならない。

### 観測による近似

[`ObserverSpace`](../Foundation/Crypto/Semantics/Probability/Observation.lean) の射 $K:X\to Y$ には、$Y$ で許可した各テスト $o:Y\to\mathrm{PMF}(\mathrm{Bool})$ を $K$ の後に実行する合成が、$X$ でも許可されるという条件が付く。分布は順向き、テストは逆向きに移り、`pair` が受理確率の一致を表す。テストごとの確率差の上限を $D_X$ とおく。

$$
D_X(p,q)=\sup_{o\,\mathrm{allowed}}
\left|\Pr_{p\,o}[\mathrm{true}]-\Pr_{q\,o}[\mathrm{true}]\right|,
\qquad D_Y(pK,qK)\le D_X(p,q).
$$

`distance_le_iff` は $D_X(p,q)\le ε$ と `ObserverBound` の同値を、`contraction` は右の不等式を与える。観測者の集合が空なら上限は0になる。計算可能な観測者に制限する場合には、合成した観測者に要する資源の証明が別途必要である。

全てのテストを許せば、[`ObserverDuality`](../Foundation/Crypto/Semantics/Probability/ObserverDuality.lean) の `event_attains` と `all_observers_iff` が全変動距離との一致を示す。[Levin・Peres・Wilmer の第4章](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf#page=63) の全変動距離の表示に対応する。ここでは `Fintype` を仮定せず、全質量が1であることから絶対収束を導く。上限の達成に使う事象は意味論上の存在であり、その判定の計算量は保証しない。

[`GameMetric`](../Foundation/Crypto/Logic/Polygraph/GameMetric.lean) では、平行な射に対する PR の距離を次のように読む。$J_f$ は元の入力とその出力の両方を残した結合分布である。

$$
J_f(x,y)=\mu_G(x)K_f(x)(y),\qquad
d_G(f,g)=\sum_x\mu_G(x)\,\mathrm{TV}(K_f(x),K_g(x))
        =\mathrm{TV}(J_f,J_g).
$$

平行な射の出力の周辺分布はどちらも $\mu_H$ なので、出力だけからこの差は見えない。`approx_iff_observers` は**結合分布**に対して全ての確率的な真偽テストの確率差が $δ$ 以下であることと、損失が一致することを合わせると、PR の近似4胞体の存在と同値になることを示す。距離 $δ$ と各経路に割り当てた損失 $\ell$ は別の量である。

`edist_zero_iff` が与える一致は入力の台の上に限られる。入力が常に `false` のとき、恒等写像と定数 `false` の写像は距離0でも、入力 `true` で違う。全ての入力が正の質量を持てば、距離0と損失の一致から射の等式が従う。

### 独立な並列実行と、相関した状態の保持

[`GameTensor`](../Foundation/Crypto/Logic/Polygraph/GameTensor.lean) は独立な並列合成を対称モノイダル構造にする。`kernels` はこれを確率核のテンソル積に送る。誤差は直列でも独立な並列でも二項の和で上から抑えられる。

[`GameFrames`](../Foundation/Crypto/Logic/Polygraph/GameFrames.lean) の `Framed C` は、ゲームに追加の状態 $C$ との結合分布を添えた対象である。$C$ をそのまま保つ核を適用して、指定された次の結合分布に移れることが持ち上げの必要十分条件になる。`lifts_iff` がこの条件を、`edist_observe` が持ち上げ前後の距離の一致を表す。同じ周辺分布だけでは条件を満たしたことにならない。

PR #17 の [`GeneralInfiniteCorrelatedRecovery`](../Foundation/Crypto/Logic/Polygraph/GeneralInfiniteCorrelatedRecovery.lean) では、幾何分布に従う自然数と実際の暗号文を組にした状態を保持する。これは台が無限でもよいという例である。有限の時間上限でこの分布を新たに生成する機械を仮定していない。

## 6. 三種類の解釈と局所条件

[`GameProofCategory`](../Foundation/Crypto/Logic/Polygraph/GameProofCategory.lean) では、関係式の族 $R$ と条件の真偽を表す述語 $P$ を固定する。計画 $p$ の必要条件が $P$ を満たすときに `Checked` を作れる。二つの計画を同じ射にするには、両者を結ぶセル $e$ が存在し、そのセルが**途中で要求する条件を全て**証明できる必要がある。`Site.arrow_eq_iff` がこの意味を与える。

条件の集合には `Finset`、損失項の出現には `Multiset` を使う。同じ仮定を二回検査しても真偽は同じだが、同じ費用の二回分は二回加算する。`Site.charges_comp` はこの重複を残す。`Action.map_cell` が生成関係と圏の法則を使って任意の複合セルへ証明を延ばし、`Action.functor` が商の上で関手を定める。

| 解釈 | 証明しなければならないこと |
|---|---|
| [統計的な経路](../Foundation/Crypto/Logic/Polygraph/GameProofCategory.lean) | 各変形で実験の核と損失が整合する。費用を数値化した和が経路の損失になる |
| [具体的上界付きの帰着](../Foundation/Crypto/Logic/Polygraph/GameProofQuantitative.lean) | 実際の実装、証拠変換、生成コード、損失関数が比較に適合する。定数の損失も許す |
| [漸近安全性付きの帰着](../Foundation/Crypto/Logic/Polygraph/GameProofComputational.lean) | 認証済みの帰着で各段階の無視可能性を保存し、観測した射の等式を示す |

後二つは共通の `QuantitativeObject` で比較する。非線形な損失関数の合成は、費用項の多重集合だけからは決まらない。[`ComputationalPath.observed_iff`](../Foundation/Crypto/Logic/Polygraph/ComputationalCategory.lean) はこの実装で、具体的上界の射が計算量的な経路の像に入るための条件を、その損失関数が無視可能性を保存することとして特徴づける。

[上界の方向付き比較と適応的な実験置換](crypto-logic.md#証明の書き換えで何を保つか) は、ここで用いた厳密な変形より広い状況を扱う。
[前提を持たない終端の解釈](issue11.md) は、出力する帰着が空の場合にも実行証拠を保持する。

## 7. 問い合わせと実測時間

[オラクル](../Foundation/Oracle/Category.lean) は、型付きプログラムの合成を実行結果、問答の履歴、秘密状態を持つ核の合成に送る。`Within.comp` は問い合わせの上限 $q,r$ を $q+r$ にする。各問い合わせを最大 $r$ 回の問い合わせを行う実装で置換すると、`Within.expand` が $qr$ を与える。`expand_result` の等式の対象は結果と最終秘密状態である。実装の内側の問い合わせまで記録した履歴が外側の履歴と一致するとは限らない。

[時間付きの核](../Foundation/Crypto/Semantics/TimedCategory.lean) は結果と実際の遷移数の**結合分布**を持つ。直列合成では、最初に得た値を次の入力に使い、経過時間を足す。`forget` は時間を忘れて普通の確率核に送る関手である。`Within.follow` は到達可能な中間値に対して後続の予算を抑える条件を使い、`Procedure.seq_bound` はさらに機械状態の受け渡しを要求する。[`TimedExecution.eval_add`](../Foundation/Crypto/Semantics/TimedExecution.lean) では、固定回数の実行を核のべきとして扱う。

これらの設計では [Gaboardi ほかの資源付き Hoare 論理](https://arxiv.org/abs/2007.11235) と [Aguirre ほかの確率的オラクル計算](https://arxiv.org/abs/2107.01155) が参考になる。今回の `Within` は各射に対する具体的な上限述語である。一般の高階確率言語や任意のグレード代数に対する完全性は対象外である。

[一様な最悪時間を持つ核の圏](../Foundation/Crypto/Semantics/TimedBudgetCategory.lean) では、核と一緒に自然数の上界を射に記録する。実際の経過時間との結合分布を残す `TimedBudget.forget` と、上界だけを加法モノイドへ送る `cost` はそれぞれ関手である。`tight_comp_le` は合成後の最小上界が各最小上界の和以下であることを示す。`strict_composition` では、後段で最大時間がかかる入力が前段から到達できず、不等号が真に厳しくなる。機械への適用では `budgeted_seq_project` が、実際の状態の受け渡しと到達可能な入力に対する後段の上界を要求する。

### 帰着コードの観測を選ぶ

[秘密接頭辞 MAC の実行](issue13.md) では、一つの帰着が三つの圏に現れる。
[証明図の射](../Foundation/Symmetric/SecretPrefixMAC/Logic.lean) は `programs_run` で生成コードを決める。
[安全性と確率の解釈](../Foundation/Symmetric/SecretPrefixMAC/Category.lean) の
`Semantics.arrow` は許容性と無視可能性を保つ安全性問題の射で、`pull_bound` と `pull_secure` が結論を引き戻す。
`Semantics.timed` はその生成コードの実行を時間上限付きの核とする。
`observe_clock` は全記録の任意の決定的な観測を合成しても、観測と経過時間の同時分布を保持する。
時間を忘れ、検証の成功を表す指示関数を引き戻すと、`expectation` により
[実際の成功確率](../Foundation/Symmetric/SecretPrefixMAC/EndToEnd.lean) が得られる。
この観測に限定した確率差の上界から、時間を含む識別差の上界を結論することはできない。

## 8. 新しい規則を追加するとき

1. まず、証明の入力と出力、固定する公開パラメータ、使用する仮定の順序を決める。純粋な構文は [`Crypto.Syntax`](../Foundation/Crypto/Proof.lean) で組み立てる。
2. 実行を伴う規則には、必要な機械、コンパイラ、許可条件を保つ証明、資源証拠を与える。上界を主張するなら優位性の不等式を、漸近安全性を主張するなら無視可能性の保存も与える。
3. 変形の前後で一致させる情報を決める。導出の構文、生成コード、実行証拠、全入力での核、入力分布を固定した距離には、それぞれ違う判定を使う。
4. 規則間の等式には、計画全体と内部の比較に必要な条件を登録する。`Action.functor` を使うと、基本関係式の像が等しいことから合成した比較の正当性が従う。
5. 実装する対象に近い既存例と、仮定を一つ外したとき成立しない例を両方調べる。[`Categorical`](../Foundation/Examples/Categorical.lean) に複製、参照値、台の外、費用の重複、問い合わせ、時間の例がある。[`CategoricalFrames`](../Foundation/Examples/CategoricalFrames.lean) はマージされた無限台の例から、任意の確率的な観測に対する上界を直接引き出す。

## 9. 調査範囲と保証の境界

2026年12月26日に、マージ前後の Git の差分、Lean の依存関係、PR #17 の[設計](polygraphic-security.md)、[証明方法](polygraphic-proof-methods.md)、[先行研究との境界](polygraphic-novelty-audit.md) を照合した。文献は量化の随伴、有限積を保つモデル、確率モナド、Markov 圏、カップリング、資源付きプログラム論理、暗号プロトコルの合成を軸に、原論文、著者の講義ノート、ライブラリの公開資料を参照した。本文中の定理名はこのリポジトリの実装を指す。文献は設計と比較の根拠であり、個々の Lean の定理はこの開発の定義に沿って検証する。

| 関連する枠組み | 今回扱う範囲 |
|---|---|
| [Ara ほかのポリグラフ](https://arxiv.org/abs/2312.00429)、[Guiraud・Malbos の高次正規化](https://arxiv.org/abs/1011.0558) | PR の型付き推論図、生成関係、指定された比較セルを利用する。一般の任意次元の自由高次圏を構成する定理は含めていない |
| [Jacobs の確率モナドと effectus](https://www.cs.ru.nl/B.Jacobs/PAPERS/probability-monads.pdf) | 事象の指示関数と非負期待値を使う。effectus の公理全体や量子計算の意味論は証明していない |
| [Markov 圏の台と絶対連続性](https://arxiv.org/abs/2308.00651) | 個々の入力における離散分布の台から関係を構成する。抽象的な台の表現可能性は前提にしない |
| [Broadbent・Karvonen の合成可能な暗号](https://arxiv.org/abs/2208.13232) | 独立な並列合成、完全秘匿性の因子分解、条件つきの相関保持を扱う。[統計的 UC 安全性](uc.md) は、対話の型、環境、シミュレータを定めた別のモデルで証明する |
| [VCVio](https://github.com/Verified-zkEVM/VCVio) と [HOPSCOTCH](https://arxiv.org/abs/2608.06261) | Lean におけるオラクル実行とゲーム変形の比較対象。既存の機械、実行証拠、ポリグラフをこの開発で使い続け、他ライブラリとの意味保存変換は仮定しない |

論理と確率の共通部分を圏論で組み立てても、具体的な全単射の構成、和の評価、コードの実行、各方式固有の正当性や仮定の証明は必要である。Lean の型理論と mathlib が基礎にあり、既存の `Prop`、`PMF`、証明木、実行可能なプログラムは引き続き利用できる。特定の暗号仮定の真偽や困難性はこの構成から導かれない。

## 10. 検証

リポジトリのルートで、[指定のツールチェーン](../lean-toolchain) と [固定された mathlib](../lakefile.toml) を使う。

```sh
lake build Foundation.All Foundation.Examples
lake env lean docs/categorical-axioms.lean
```

[公理の確認用ファイル](categorical-axioms.lean) には、述語の随伴、積の保存、健全性、コンパイル、確率の変換、観測による特徴づけ、PR #17 の無限台の例を含めている。`#print axioms` は各宣言が推移的に依存する公理を表示する。すべての外部依存を独立に再検証する操作ではない。
