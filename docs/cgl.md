# CGL ハッシュの検証範囲

`import Foundation.Isogeny.CGL` で [Charles・Goren・Lauter の原論文](https://eprint.iacr.org/2006/021.pdf#page=3)
の第3〜6節に対応する、次数 2 の超特異同種写像グラフ上のハッシュを使えます。
入力の 1 ビットにつき商曲線を一度計算し、最後の曲線の j 不変量を返します。

## 使い方

```lean
import Foundation.Isogeny.CGL

open CGL CGL.Example

example (m : List Bool) :
    Walk start.digest none (path (fromDart select) start m) (evaluate m) :=
  walk m

example (n : Nat) (A : PMF (BitVec n × BitVec n)) :
    Foundation.Probability.eventProb A
      (Collision (fixed K n) (fromDart select) start) =
    Foundation.Probability.eventProb
      (A.map (paths (fixed K n) (fromDart select) start))
      (Diamond start.digest n n) :=
  probability _ _ _ parameters valid A
```

[Example](../Foundation/Isogeny/CGL/Example.lean) は $K=\mathbb F_{13}[i]/(i^2-2)$ を使う
算術検査用の例です。開始曲線、3 本の有向辺に対する根の選択、任意長の入力についての歩道の正当性を
Lean で検証しています。小さな体に対する安全性の主張はありません。

## 何を証明したか

係数 $(a,b)$ は $y^2=x(x^2+ax+b)$ と、次の一手で禁止する核 $(0,0)$ を表します。
最初に禁止する核も公開パラメータに含めます。
[2 同種写像の公式](https://danielnaylor.uk/notes/III/Lent/EC/HTML/ECse5.html)
に従い、選んだ根へ原点を移してから $(a,b)\mapsto(-2a,a^2-4b)$ を適用します。
有向辺の識別子 $u=a^2/b$ を使い、同じ頂点の対を結ぶ辺も区別します。

| Lean の定理 | 内容 |
|---|---|
| `Curve.elliptic`, `Curve.j_eq` | 非特異性と mathlib の j 不変量との一致 |
| `Curve.image_on_curve`, `Curve.image_root` | 核を除くアフィン点が商曲線上に移り、残りの 2 捩れ点が双対の核に入る |
| `Curve.push_valid`, `Curve.kernel`, `Curve.double_x`, `Curve.double_y` | 無限遠点と核を扱う全域写像の正しさ。2 捩れ点を除くと連続する二つの商が座標を戻した後に接線による倍算と一致 |
| `Parameters.denominators` | 任意長の有効な実行で出力計算の二つの分母は非零 |
| `Curve.quotient_trace`, `Curve.mark_trace` | 有限体での有理点数を二次指標で数え、商と座標移動がトレースを保存 |
| `trace_norm`, `Valid.nonexceptional` | 標数を法とするトレースは Hasse 係数のノルム。$p\equiv1\pmod{12}$ では対象の j は 0, 1728 と異なる |
| `valid_iff`, `of_darts` | 根の選択の検査を次数 $(p-1)/4$ の一変数多項式の零点に限定できる |
| `Parameters.run_valid`, `Parameters.correct` | 全反復で非特異性とトレース条件を維持し、双対辺への引き返しを避けて正しい終点を返す |
| `Parameters.injective`, `path_length` | 異なるビット列は異なる有向辺列を作り、歩数は入力長と等しい |
| `collision_iff`, `probability`, `random_start` | 2 回の順方向評価で衝突事象とグラフ事象が一致し、任意の同時分布・公開開始曲線の分布で確率を保存 |
| `secure` | 許容クラスの閉性とグラフ問題の仮定から衝突確率の無視可能性を導出 |

## 仮定と境界

- `Valid` は非特異性に加え、$p$ がフロベニウス跡を割るという
  [超特異性の判定条件](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_s_13.pdf#page=4)
  を使います。幾何学的な超特異性の定義との同値性、射影曲線上の群準同型の構成は使っていません。
- 一般の体では `Parameters` と有効な開始曲線が必要です。$p\equiv1\pmod{12}$ の二次拡大体なら
  `of_splitting` から全ての有効な方程式で残りの二次因子が分解することと、体の列挙で構成できます。
  `of_darts` を使う場合は零点ごとの選択表があれば十分です。列挙の効率性は主張していません。
- `fixed F n` は下位ビットから読み、$n$ 歩の歩道を 2 本扱います。`bounded F n` では長さの異なる
  入力も許すため、グラフ仮定も各々が $n$ 歩以下の 2 本に変わります。どちらも出力は体の元全体です。
  別の入出力符号化を使う場合は `Format` に単射の証明を渡します。
- `Diamond` は公開始点を出て、同じ終点に至る異なる非後戻り歩道の組を受理します。
  根の順序や最初に禁止した核を知る必要のないグラフ上の述語です。これを満たす確率が選んだ計算量クラスで
  無視可能であることと、入力の符号化および 2 回の順方向評価がクラスに収まることが `secure` の仮定です。
  任意の 2 曲線間の同種写像探索や原像計算に関する安全性は導いていません。
