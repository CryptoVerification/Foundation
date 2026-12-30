module

public import Foundation.Crypto.Logic.Polygraph.ResearchBudget

/-!
# Distinguish the game hop loss from the kernel comparison error

For the two-rule catalogue, the price of an extension is the allocated
loss of the appended path. Repetition multiplies the prior loss by two.
Neither quantity is inferred from the comparison error.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.ResearchBudget.Example
open CryptoLogic.Polygraph.Experiment Foundation.Probability
open GeneralApproximateGameCoherence
open scoped ENNReal

noncomputable section

variable {x y : Point} {bs : List Charge}

def allowance {i : Fin 2} {b : Charge} (r : Catalog i x y b) : ℝ≥0∞ :=
  match r with
  | .extend (v := v) _ => v.loss
  | .repeatLoop _ _ => 0

theorem loss_step {i : Fin 2} {b : Charge} (r : Catalog i x y b) :
    y.q.loss = b.copies * x.q.loss + allowance r := by
  cases r <;> simp [allowance, GameCoherence.Path.loss, two_mul]

/-- Only the loss charged by each newly appended segment is tested. -/
def Within (B : ℝ≥0∞) : {a c : Point} → {cs : List Charge} → Trace Catalog a c cs → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .cons _ r tail => allowance r ≤ B ∧ Within B tail

theorem loss_envelope (path : Trace Catalog x y bs) {B : ℝ≥0∞} (ok : Within B path)
    (w : Nat) (seed : x.q.loss ≤ w * B) : y.q.loss ≤ load bs w * B := by
  induction path generalizing w with
  | nil => exact seed
  | @cons a c d b tail i r rest ih =>
    change allowance r ≤ B ∧ Within B rest at ok
    apply ih ok.2 (b.copies * w + 1)
    rw [loss_step r]
    calc
      _ ≤ (b.copies : ℝ≥0∞) * (w * B) + B := add_le_add (mul_le_mul_right seed _) ok.1
      _ = _ := by simp [add_mul, mul_assoc]

/-- One run yields an endpoint gap, an independent comparison of conditional
kernels, and a bound on primitive step occurrences in the second path. -/
theorem joint_bound (path : Trace Catalog x y bs) {B e E : ℝ≥0∞} {T : Nat}
    (seed : Cell4 x.p x.q e) (base : x.q.loss ≤ B ∧ e ≤ E ∧ steps x.q ≤ T)
    (ok : Within B path) (budget : ∀ b ∈ bs, b.error ≤ E ∧ b.overhead ≤ T) :
    probabilityGap y.left.probability y.right.probability ≤ load bs 1 * B ∧
    GeneralKernelVariation.distance y.left.program.eval y.p.kernel y.q.kernel ≤ load bs 1 * E ∧
    steps y.q ≤ load bs 1 * T := by
  have result := path.run checked (e := e) (t := steps x.q) ⟨trivial, seed, le_rfl⟩
  have env := envelope bs 1 (steps x.q) T e E budget
    (by simpa using base.2.1) (by simpa using base.2.2)
  exact ⟨y.q.sound.trans (loss_envelope path ok 1 (by simpa using base.1)),
    result.comparison.sound.kernel_bound.trans env.1, result.charged.trans env.2⟩

theorem joint_asymptotic {src dst : Nat → Point} {charges : Nat → List Charge}
    {e B E : Nat → ℝ≥0∞} {T : Nat → Nat}
    (paths : ∀ n, Trace Catalog (src n) (dst n) (charges n))
    (seed : ∀ n, Cell4 (src n).p (src n).q (e n))
    (base : ∀ n, (src n).q.loss ≤ B n ∧ e n ≤ E n ∧ steps (src n).q ≤ T n)
    (ok : ∀ n, Within (B n) (paths n))
    (budget : ∀ n, ∀ b ∈ charges n, b.error ≤ E n ∧ b.overhead ≤ T n)
    (secure : Negligible B) (close : Negligible E) (small : PolynomiallyBounded T)
    (poly : PolynomiallyBounded (fun n => load (charges n) 1)) :
    Negligible (fun n => probabilityGap (dst n).left.probability (dst n).right.probability) ∧
    Negligible (fun n => GeneralKernelVariation.distance
      (dst n).left.program.eval (dst n).p.kernel (dst n).q.kernel) ∧
    PolynomiallyBounded (fun n => steps (dst n).q) := by
  have h := fun n => joint_bound (paths n) (seed n) (base n) (ok n) (budget n)
  exact ⟨Negligible.mono (fun n => (h n).1) (secure.mul_polynomial poly),
    Negligible.mono (fun n => (h n).2.1) (close.mul_polynomial poly),
    PolynomiallyBounded.mono (fun n => (h n).2.2) (poly.mul small)⟩

/-- Transfer an ideal endpoint's guarantee relative to any baseline.
For a guessing game one can take the constant baseline 1/2. -/
theorem transfer_baseline {dst : Nat → Point} {baseline : Nat → ℝ≥0∞}
    (gap : Negligible (fun n =>
      probabilityGap (dst n).left.probability (dst n).right.probability))
    (ideal : Negligible (fun n => probabilityGap (dst n).right.probability (baseline n))) :
    Negligible (fun n => probabilityGap (dst n).left.probability (baseline n)) :=
  Negligible.mono (fun n => probabilityGap.triangle _ (dst n).right.probability _)
    (gap.add ideal)

end
end CryptoLogic.Polygraph.ResearchBudget.Example
