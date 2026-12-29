module

public import Foundation.FiatShamir.Sigma

/-!
# Expectation rules for the signature games
-/

@[expose] public section

namespace FiatShamir

open Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {X Y : Type}

/-- Weakest precondition at the unique input of a state. -/
def mean (μ : PMF X) (f : X → ℝ≥0∞) := Kernel.wp (Kernel.state μ) f ()

theorem mean_mono (μ : PMF X) {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    mean μ f ≤ mean μ g := Kernel.wp_mono _ h ()

theorem mean_add (μ : PMF X) (f g : X → ℝ≥0∞) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp only [mean, Kernel.wp, mul_add, ENNReal.tsum_add]

@[simp] theorem mean_const (μ : PMF X) (a : ℝ≥0∞) : mean μ (fun _ => a) = a := by
  simp only [mean, Kernel.wp, Kernel.state, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

@[simp] theorem mean_pure (x : X) (f : X → ℝ≥0∞) : mean (PMF.pure x) f = f x :=
  congrFun (Kernel.wp_det (fun _ : Unit => x) f) ()

theorem mean_bind (μ : PMF X) (k : X → PMF Y) (f : Y → ℝ≥0∞) :
    mean (μ.bind k) f = mean μ (fun x => mean (k x) f) :=
  congrFun (Kernel.wp_seq (Kernel.state μ) k f) ()

theorem mean_sum (μ : PMF X) {ι : Type} [Fintype ι] (f : X → ι → ℝ≥0∞) :
    mean μ (fun x => ∑ i, f x i) = ∑ i, mean μ (fun x => f x i) := by
  simp only [mean, Kernel.wp, Kernel.state, Finset.mul_sum]
  simpa only [tsum_fintype] using
    (ENNReal.tsum_comm (f := fun x i => μ x * f x i))

theorem mean_indicator (μ : PMF X) (P : X → Prop) :
    mean μ (fun x => if P x then 1 else 0) = eventProb μ P := by
  simp [eventProb_eq_wp, mean, Kernel.wp, Set.indicator_apply]

theorem win_bind (μ : PMF X) (k : X → PMF Bool) :
    winProb (μ.bind k) = mean μ (fun x => winProb (k x)) :=
  eventProb_bind_eq μ k _

theorem mean_le_loss (μ : PMF X) {f g : X → ℝ≥0∞} {δ : ℝ≥0∞}
    (h : ∀ x ∈ μ.support, f x ≤ g x + δ) : mean μ f ≤ mean μ g + δ := by
  suffices mean μ f ≤ mean μ (fun x => g x + δ) by simpa [mean_add] using this
  apply ENNReal.tsum_le_tsum
  intro x
  change μ x * f x ≤ μ x * (g x + δ)
  by_cases hz : μ x = 0
  · simp [hz]
  exact mul_le_mul_right (h x ((PMF.mem_support_iff _ _).mpr hz)) _

private theorem cross (a b : ℝ≥0∞) (h : a ≤ b) :
    a * b + a * b ≤ a ^ 2 + b ^ 2 := by
  have e (x : ℝ≥0∞) : x * b = x * a + x * (b - a) := by
    rw [← mul_add, add_tsub_cancel_of_le h]
  calc
    _ = (a * a + a * (b - a)) + b * a := by rw [← e, mul_comm b a]
    _ ≤ (a * a + b * (b - a)) + b * a :=
      add_le_add (add_le_add le_rfl (mul_le_mul_left h _)) le_rfl
    _ = _ := by rw [sq, sq, e b, add_assoc, add_comm (b * (b - a))]

/-- Jensen's inequality for the square, including countably supported plans. -/
theorem mean_sq (μ : PMF X) (f : X → ℝ≥0∞) :
    (mean μ f) ^ 2 ≤ mean μ (fun x => f x ^ 2) := by
  have pair : ∀ a b : ℝ≥0∞, a * b + a * b ≤ a ^ 2 + b ^ 2 := by
    intro a b
    rcases le_total a b with h | h
    · exact cross a b h
    · simpa only [mul_comm b a, add_comm (b ^ 2)] using cross b a h
  have left (a : ℝ≥0∞) : mean μ (fun x => a * f x) = a * mean μ f := by
    simp only [mean, Kernel.wp, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => mul_left_comm _ _ _
  have right (a : ℝ≥0∞) : mean μ (fun x => f x * a) = mean μ f * a := by
    simp only [mean, Kernel.wp, ← ENNReal.tsum_mul_right, mul_assoc]
  have e := mean_mono μ fun x => mean_mono μ fun y => pair (f x) (f y)
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  simpa only [mean_add, mean_const, left, right, two_mul, sq] using e

end
end FiatShamir
