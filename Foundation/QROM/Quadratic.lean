module

public import Foundation.QROM.Game
import Mathlib.Tactic.Linarith

/-!
# Weighted square bound for a coherent continuation

The squared amplitude of a sum is controlled before averaging over any
classical coins. This remains true for adaptive measurements and signing.
-/

@[expose] public section

namespace QROM

open FiatShamir
open scoped ENNReal
noncomputable section

theorem scale {X : Type} (μ : PMF X) (a : ℝ≥0∞) (f : X → ℝ≥0∞) :
    a * mean μ f = mean μ (fun x => a * f x) := by
  simp only [mean, Foundation.Probability.Kernel.wp, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

private theorem weighted (n : ℝ) (hn : 0 ≤ n) (a b c : ℝ) :
    n * ((a + b - c) * (a + b - c)) ≤
      (n + 2) * (a * a + n * (b * b + c * c)) := by
  have h := add_nonneg (add_nonneg (sq_nonneg (a - n*b)) (sq_nonneg (a + n*c)))
    (mul_nonneg hn (sq_nonneg (b + c)))
  linarith only [h]

private theorem point (n : Nat) (a b c : ℂ) :
    n * ENNReal.ofReal (Complex.normSq (a + b - c)) ≤ (n + 2 : ℝ≥0∞) *
      (ENNReal.ofReal (Complex.normSq a) +
        n * (ENNReal.ofReal (Complex.normSq b) + ENNReal.ofReal (Complex.normSq c))) := by
  have h : (n : ℝ) * Complex.normSq (a + b - c) ≤
      (n + 2 : ℝ) * (Complex.normSq a + n * (Complex.normSq b + Complex.normSq c)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im]
    linarith only [weighted n (Nat.cast_nonneg _) a.re b.re c.re,
      weighted n (Nat.cast_nonneg _) a.im b.im c.im]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Complex.normSq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Complex.normSq_nonneg _)
        (Complex.normSq_nonneg _))), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_add (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)] at he
  simpa using he

private theorem mass_bound {X : Type} [Fintype X] (n : Nat) (a b c : X → ℂ) :
    n * mass (a + b - c) ≤ (n + 2 : ℝ≥0∞) * (mass a + n * (mass b + mass c)) := by
  simp only [mass, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => point n (a i) (b i) (c i)

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]

/-- Weighted Cauchy inequality for the entire suffix after one oracle call. -/
theorem Program.quadratic (H : I → BitVec b) (signer : M → PMF Sig)
    (verify : M → Sig → Bool) (p : Program I b W M Sig) (log : List M) (n : Nat)
    (x y z : Basis I b W → ℂ) :
    let f := score H signer verify p log
    n * f (x + y - z) ≤ (n + 2 : ℝ≥0∞) * (f x + n * (f y + f z)) := by
  induction p generalizing log x y z with
  | submit =>
    simp only [score]
    split_ifs <;> simp [mass_bound]
  | gate g k ih =>
    simp only [score, map_add, map_sub]
    exact ih _ _ _ _
  | query k ih =>
    simp only [score, map_add, map_sub]
    exact ih _ _ _ _
  | measure label k ih =>
    have lin : ∀ a, project label a (x + y - z) =
        project label a x + project label a y - project label a z := by
      intro a
      funext i
      simp [project]
      split <;> simp
    simp only [score, lin, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ih i _ _ _ _
  | draw μ k ih =>
    simp only [score, ← mean_add, scale]
    exact mean_mono μ fun i => ih i _ _ _ _
  | sign m k ih =>
    simp only [score, ← mean_add, scale]
    exact mean_mono _ fun i => ih i _ _ _ _

end
end QROM
