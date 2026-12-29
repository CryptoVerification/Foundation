module

public import Foundation.QROM.Partition
public import Foundation.Crypto.Semantics.Probability.FiniteFunction

/-!
# A fresh-message identification game in the QROM

The verifier challenge is independent of the original oracle and every action
before the cut. Classical signing continues to use the original oracle.
The only update is in the coherent oracle supplied to the suffix.
-/

@[expose] public section

namespace QROM.Program

open FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]
  (signer : (I → BitVec b) → M → PMF Sig)
  (test : I → BitVec b → M → Sig → Bool)

/-- Choose uniformly among the 2q hash positions (before or after) and the
final output. Sum over the actually measured address, never guessing it.
Padding beyond termination loses. -/
def identify (p : Program I b W M Sig) (q : Nat) (ψ : Basis I b W → ℂ) : ℝ≥0∞ :=
  (slots q : ℝ≥0∞)⁻¹ * mean (uniform (I → BitVec b)) fun H =>
    mean (uniform (BitVec b)) fun c => ∑ i, cuts H i c (signer H) (test i c) p [] ψ

theorem identify_le (unique : ∀ c m σ i j, test i c m σ = true → test j c m σ = true → i = j)
    (p : Program I b W M Sig) (q : Nat) (hq : p.Queries q) (ψ : Basis I b W → ℂ) :
    p.identify signer test q ψ ≤ mass ψ := by
  unfold identify
  have avg {X : Type} (μ : PMF X) {f : X → ℝ≥0∞} {a} (h : ∀ x, f x ≤ a) :
      mean μ f ≤ a := (mean_mono μ h).trans (mean_const μ _).le
  have h := avg (uniform (I → BitVec b)) fun H => avg (uniform (BitVec b)) fun c =>
    cuts_le H (signer H) c (fun i => test i c) (unique c) p q hq [] ψ
  apply (mul_le_mul_right h _).trans
  rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (slots_pos q).ne')
    (ENNReal.natCast_ne_top _), one_mul]

private theorem resample (i : I) (f : (I → BitVec b) → ℝ≥0∞) :
    mean (uniform (I → BitVec b)) f =
      mean (uniform (I → BitVec b)) fun H =>
        mean (uniform (BitVec b)) fun c => f (Function.update H i c) := by
  have e := congrArg (fun μ => mean μ f) (uniform_function_resample (Range := BitVec b) i)
  simp only [PMF.map, mean_bind, Function.comp_apply, mean_pure] at e
  exact e.symm

/-- Measure-and-reprogram with a classical signing oracle. Locality on other
messages and rejection of previously signed messages let us keep the original
signing oracle throughout the identification experiment. -/
theorem reduction (target : I → M) (verify : (I → BitVec b) → M → Sig → Bool)
    (split : ∀ H m σ, (∑ i, if test i (H i) m σ then (1 : ℝ≥0∞) else 0) =
      if verify H m σ then 1 else 0)
    (only : ∀ i c m σ, test i c m σ = true → m = target i)
    (locality : ∀ H H' i, (∀ j, j ≠ i → H j = H' j) →
      ∀ m, m ≠ target i → signer H m = signer H' m)
    (p : Program I b W M Sig) (q : Nat) (hq : p.Queries q) (ψ : Basis I b W → ℂ) :
    mean (uniform (I → BitVec b)) (fun H => score H (signer H) (verify H) p [] ψ) ≤
      ((slots q ^ 2 : Nat) : ℝ≥0∞) * p.identify signer test q ψ := by
  have e : ∀ H, score H (signer H) (verify H) p [] ψ =
      ∑ i, score H (signer H) (test i (H i)) p [] ψ := fun H =>
    (partition H (signer H) _ _ (split H) p [] ψ).symm
  simp_rw [e]
  unfold identify
  rw [Nat.cast_pow, sq, mul_assoc, ← mul_assoc (slots q : ℝ≥0∞) (slots q : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (slots_pos q).ne')
      (ENNReal.natCast_ne_top _), one_mul]
  simp only [mean_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [resample i, scale]
  apply mean_mono
  intro H
  rw [scale]
  apply mean_mono
  intro c
  rw [Function.update_self]
  rw [signer_congr _ _ (signer H) (target i) _ (only i c)
    (locality _ H i (fun j hj => Function.update_of_ne hj _ _))]
  exact reprogram H i c (signer H) (test i c) p q hq [] ψ

end
end QROM.Program
