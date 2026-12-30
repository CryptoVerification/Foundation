module

public import Foundation.FiatShamir.Passive

/-!
# From chosen-message forgery to passive impersonation and hint-assisted wHVZK
-/

@[expose] public section

namespace FiatShamir.Sigma

open Foundation.Probability
open scoped ENNReal
noncomputable section

variable (S : Sigma) {M : Type}

/-- Fixed first stage used in both transcript experiments. -/
def passive (A : S.Statement → S.Forger M) (h : Nat) (v : S.View) : PMF S.Plan :=
  (uniform (Fin (h + 1))).bind fun i => S.pick v.1 (A v.1) [] [] v.2 i.val

/-- The wHVZK observer plays the verifier against the passive impersonator. -/
def observer (A : S.Statement → S.Forger M) (h : Nat) (v : S.View) : PMF Bool :=
  (S.passive A h v).bind (S.test v.1)

private theorem scale {Y : Type} (μ : PMF Y) (f : Y → ℝ≥0∞) (b : ℝ≥0∞) :
    b * mean μ f = mean μ (fun y => b * f y) := by
  simp only [mean, Kernel.wp, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

private theorem uniform_sum (h : Nat) (f : Fin (h + 1) → ℝ≥0∞) :
    ((h + 1 : Nat) : ℝ≥0∞) * mean (uniform (Fin (h + 1))) f = ∑ i, f i := by
  rw [scale]
  simp only [mean, Kernel.wp, Kernel.state, uniform, PMF.uniformOfFintype_apply,
    Fintype.card_fin, tsum_fintype, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h))
      (ENNReal.natCast_ne_top _), one_mul]

/-- Quantitative classical ROM reduction. No separate assumption about programming,
guessing a query, pre-sampling the transcript oracle or simulating it is needed. -/
theorem forgery_le (A : S.Statement → S.Forger M) (h q : Nat)
    (bounded : ∀ x, S.Bounded (A x) h q) {δ : ℝ≥0∞} (spread : S.Spread δ) :
    winProb (S.game A) ≤
      ((h + 1 : Nat) : ℝ≥0∞) * winProb ((S.real q).bind (S.observer A h)) +
      q * (((h + q : Nat) : ℝ≥0∞) * δ) := by
  simp only [game, real, PMF.bind_bind, PMF.pure_bind]
  rw [win_bind, win_bind, scale]
  apply mean_le_loss
  intro k hk
  apply (S.programming spread k hk (A k.1) [] [] h q (h + q) (bounded _) (by simp)).trans
  apply add_le_add _ le_rfl
  rw [win_bind, scale]
  rw [eventProb_bind_eq]
  apply mean_mono
  intro ts
  simp only [observer, passive, PMF.bind_bind]
  rw [win_bind, uniform_sum]
  have e : (fun o : S.Result M => o.isSome = true) = S.newAt [] := by
    funext o
    cases o <;> simp [newAt]
  rw [e]
  exact S.slots k.1 (A k.1) [] [] ts h q (bounded _)

/-- Hint-assisted passive impersonation with the same first-stage algorithm. -/
def hinted {H : Type} (hint : S.Statement → PMF H) (sim : S.Simulator H)
    (A : S.Statement → S.Forger M) (h q : Nat) : PMF Bool :=
  (S.simulated hint sim q).bind (S.observer A h)

/-- The entire replacement of the passive transcript bank costs one batch gap. -/
theorem withHints {H : Type} (hint : S.Statement → PMF H) (sim : S.Simulator H)
    (A : S.Statement → S.Forger M) (h q : Nat)
    (bounded : ∀ x, S.Bounded (A x) h q) {δ : ℝ≥0∞} (spread : S.Spread δ) :
    winProb (S.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) *
      (S.gap hint sim q (S.observer A h) + winProb (S.hinted hint sim A h q)) +
      q * (((h + q : Nat) : ℝ≥0∞) * δ) := by
  apply (S.forgery_le A h q bounded spread).trans
  exact add_le_add (mul_le_mul_right (tsub_le_iff_right.mp (le_max_left _ _)) _) le_rfl

end
end FiatShamir.Sigma
