module

public import Foundation.Probability.Events

/-!
# Boolean experiments

Acceptance probabilities and bounds on their absolute differences under a shared random draw.
-/

@[expose] public section

namespace Foundation.Probability

open scoped ENNReal

/-- Acceptance probability of a Boolean experiment. -/
noncomputable def winProb (game : PMF Bool) : ℝ≥0∞ := eventProb game (· = true)

/-- For a Boolean law the winning event is a singleton. -/
theorem winProb_eq (game : PMF Bool) : winProb game = game true :=
  game.toOuterMeasure_apply_singleton true

@[simp] theorem winProb_true : winProb (PMF.pure true) = 1 := by
  simp [winProb, eventProb_pure]

@[simp] theorem winProb_false : winProb (PMF.pure false) = 0 := by
  simp [winProb, eventProb_pure]

/-- Probability gaps cannot exceed one. -/
theorem winProb_gap_le_one (l r : PMF Bool) : probabilityGap (winProb l) (winProb r) ≤ 1 :=
  max_le (tsub_le_self.trans (eventProb_le_one l _)) (tsub_le_self.trans (eventProb_le_one r _))

variable {X : Type}

private theorem winProb_bind_le (law : PMF X) (l r cost : X → PMF Bool)
    (h : ∀ x, winProb (l x) ≤ winProb (r x) + winProb (cost x)) :
    winProb (law.bind l) ≤ winProb (law.bind r) + winProb (law.bind cost) := by
  unfold winProb at *
  rw [eventProb_bind_eq, eventProb_bind_eq, eventProb_bind_eq, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => by
    rw [← mul_add]
    exact mul_le_mul' (le_refl _) (h x)

/-- Average conditional gap estimates over a shared draw, preserving the cost distribution. -/
theorem winProb_gap_bind (law : PMF X) (l r cost : X → PMF Bool)
    (h : ∀ x, probabilityGap (winProb (l x)) (winProb (r x)) ≤ winProb (cost x)) :
    probabilityGap (winProb (law.bind l)) (winProb (law.bind r)) ≤ winProb (law.bind cost) := by
  simp only [probabilityGap, max_le_iff, tsub_le_iff_left] at h ⊢
  exact ⟨winProb_bind_le law l r cost (fun x => (h x).1),
    winProb_bind_le law r l cost (fun x => (h x).2)⟩

end Foundation.Probability
