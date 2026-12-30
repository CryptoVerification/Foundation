module

public import Foundation.Isogeny.SQIsign.Signer

/-!
# From classical tests to subnormalized quantum continuations
-/

@[expose] public section

namespace SQIsign

open Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

variable {X Y : Type} {p q r : PMF X} {δ ε : ℝ≥0∞}

theorem Loss.trans (h : Loss p q δ) (k : Loss q r ε) : Loss p r (δ+ε) := by
  intro f a bound
  apply (h f a bound).trans
  rw [mul_add, add_comm (a*δ), ← add_assoc]
  exact add_le_add (k f a bound) le_rfl

theorem Loss.bind (h : Loss p q δ) (f : X → PMF Y) :
    Loss (p.bind f) (q.bind f) δ := by
  intro g a bound
  rw [mean_bind, mean_bind]
  exact h _ _ fun x => (mean_mono (f x) bound).trans (mean_const _ _).le

private def coin (a : ℝ≥0∞) (h : a ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then a else 1-a) (by simp [h])

/-- A bound against all randomized Boolean tests controls all bounded
nonnegative scores with a loss proportional to their common upper bound. -/
theorem Close.loss (h : Close p q δ) : Loss p q δ := by
  intro f a bound
  by_cases zero : δ = 0
  · have le (x : X) : p x ≤ q x := by
      have e := h.point x
      rw [zero, add_zero] at e
      exact (p.toOuterMeasure_apply_singleton x).symm.le.trans
        (e.trans (q.toOuterMeasure_apply_singleton x).le)
    exact le_trans (ENNReal.tsum_le_tsum (fun x => mul_le_mul_left (le x) (f x)))
      le_self_add
  by_cases inf : a = ⊤
  · simp [inf, ENNReal.top_mul zero]
  by_cases nz : a = 0
  · have e : f = fun _ => 0 := funext fun x => le_antisymm ((bound x).trans nz.le) zero_le
    simp [e]
  have small (x : X) : f x / a ≤ 1 :=
    (ENNReal.div_le_iff nz inf).mpr (by rw [one_mul]; exact bound x)
  let D (x : X) := coin (f x / a) (small x)
  have test (x : X) : winProb (D x) = f x / a := by
    rw [winProb_eq]
    simp [D, coin]
  have e : probabilityGap (winProb (p.bind D)) (winProb (q.bind D)) ≤ δ := h D trivial
  rw [win_bind, win_bind, probabilityGap, max_le_iff, tsub_le_iff_left] at e
  have scaled := mul_le_mul_right e.1 a
  simp only [mul_add, QROM.scale, test, ENNReal.mul_div_cancel nz inf] at scaled
  exact scaled

end
end SQIsign
