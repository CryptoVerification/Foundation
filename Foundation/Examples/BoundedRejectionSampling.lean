module

public import Foundation.Machine.Rejection.Adaptive
public import Foundation.Machine.Rejection.Resources
public import Foundation.Symmetric.BoundedRejectionPadCertificate

/-!
# Rejection sampling with a bounded number of attempts
-/

public section

namespace Machine.Examples.BoundedRejection
open Machine.BoundedRejectionSampling
open Foundation.Probability
open scoped ENNReal
set_option maxRecDepth 6000

/-- An all-one random stream rejects twice before the physical halt. -/
theorem two_rejections :
    let start := Configuration.initial (input 2 [true, true])
    let final := runWithBits program start 107 (fun _ => true)
    final.halted = true ∧ final.outputBits = [] := by decide

/-- The second candidate succeeds. The rejected first candidate has been
erased and no longer appears on the output tape. -/
theorem retry_success :
    let start := Configuration.initial (input 2 [true, true])
    let final := runWithBits program start 89 (fun i => decide (i.val < 59))
    final.halted = true ∧ final.outputBits = [false, false] := by decide

theorem no_trials (q : Nat) [NeZero q] : sample q 0 = PMF.pure none := by
  rw [sample_eq, zero_trials]

theorem one_modulus (r : Nat) : sample 1 (r + 1) = PMF.pure (some [false]) := by
  rw [sample_eq]
  exact modulus_one r

theorem malformed :
    let raw := input 2 [true, false]
    evalWithin program raw (budget raw.length) = PMF.pure (some []) :=
  eval_invalid 2 _ (.inr ⟨[true], rfl⟩)

theorem no_delimiter :
    evalWithin program [true, true, true] (budget 3) = PMF.pure (some []) :=
  eval_missing 3

theorem modulus_three (r : Nat) : sample 3 r none = (1 / 4 : ℝ≥0∞) ^ r := by
  rw [sample_eq, show (3 : Nat).bits = [true, true] by decide]
  simp only [outcomes, List.cons.injEq, reduceCtorEq, and_false, false_and, if_false]
  rw [RejectionSampling.trialWeights_none, RejectionSampling.candidateTrial_none]
  norm_num [Binary.value]

theorem two_failure_mass : sample 3 2 none = (1/16 : ℝ≥0∞) := by
  rw [modulus_three, one_div, ← ENNReal.inv_pow, one_div]
  norm_num

theorem modulus_two (r : Nat) : sample 2 r none = (1 / 2 : ℝ≥0∞) ^ r := by
  rw [sample_eq, show (2 : Nat).bits = [false, true] by decide]
  simp [outcomes, RejectionSampling.trialWeights_none, RejectionSampling.candidateTrial_none,
    Binary.value]
  norm_num [ENNReal.div_eq_inv_mul]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- The first sample selects the next modulus. No independence is used
to bound the probability of either call reporting failure. -/
theorem two_adaptive_calls (r : Nat) :
    let choose := fun history : List (List Bool) =>
      if history.head? = some [false, false] then 2 else 3
    let step := realStep choose (fun _ => r) (fun history code => code :: history)
    TruncatedExecution.calls step 2 [] none ≤ (2 : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ r := by
  intro choose step
  have h := adaptive_bound choose (fun _ => r) (fun history code => code :: history)
    [] 2 r (by intro s _; exact ⟨by unfold choose; split <;> decide, le_rfl⟩)
  simpa only [Nat.cast_ofNat] using h.1

/-- Polynomial time alone allows this completely unsuccessful sampler. -/
theorem zero_allowance : PolynomiallyBounded (fun _ => 0) ∧
    ¬ Negligible (error (fun _ => 0)) := by
  refine ⟨PolynomiallyBounded.zero, ?_⟩
  intro negligible
  obtain ⟨n, hn, h⟩ := ((Filter.eventually_ge_atTop 1).and (negligible 0)).exists
  have small : invPoly (0 + 1) n < 1 := by
    rw [invPoly, pow_one, ENNReal.inv_lt_one]
    exact_mod_cast (show 1 < n + 1 by omega)
  exact (not_lt_of_ge (show 1 ≤ invPoly (0 + 1) n by simpa [error] using h)) small

open Foundation.Symmetric.OneTimePad.BoundedRejection

/-- A one-bit pad attains the geometric upper bound. -/
theorem one_bit_gap (r : Nat → Nat) (n : Nat) (I : (goal (fun _ => 1) r).Instance n) :
    (goal (fun _ => 1) r).advantage n I detectsFailure = (1/2 : ℝ≥0∞) ^ (r n) := by
  rw [detects_failure]
  exact modulus_two (r n)

end Machine.Examples.BoundedRejection
