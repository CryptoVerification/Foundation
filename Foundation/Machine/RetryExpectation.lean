module

public import Foundation.Machine.LimitExecution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Expected cost of retries
-/

public section

namespace Machine

open scoped ENNReal

/-- Geometric retry bounds charge preparation and continuation work from
retained configurations exactly as for the original fresh-input evaluator. -/
theorem expectedStepsFrom_le_of_timeout_blocks_after {p : Program} {start : Configuration}
    (preparation block : Nat) [NeZero block] (ratio : ℝ≥0∞)
    (h : ∀ trials : Nat,
      timeoutProbabilityFrom p start (preparation + trials * block) ≤ ratio ^ trials) :
    expectedStepsFrom p start ≤ (preparation : ℝ≥0∞) + (block : ℝ≥0∞) * (1 - ratio)⁻¹ := by
  have hEach (steps : Nat) : timeoutProbabilityFrom p start (steps + preparation) ≤
      ratio ^ (steps / block) := by
    exact (timeoutProbabilityFrom_antitone p start (by
      have := Nat.div_mul_le_self steps block
      omega : preparation + (steps / block) * block ≤ steps + preparation)).trans
        (h (steps / block))
  have hTail : (∑' steps : Nat, timeoutProbabilityFrom p start (steps + preparation)) ≤
      (block : ℝ≥0∞) * (1 - ratio)⁻¹ := by
    calc
      _ ≤ ∑' steps : Nat, ratio ^ (steps / block) := ENNReal.tsum_le_tsum hEach
      _ = ∑' pair : Nat × Fin block, ratio ^ pair.1 := by
        simpa using (Nat.divModEquiv block).tsum_eq (fun pair : Nat × Fin block => ratio ^ pair.1)
      _ = _ := by
        rw [ENNReal.tsum_prod']
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  unfold expectedStepsFrom
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := preparation)]
  apply add_le_add _ hTail
  calc
    _ ≤ ∑ _steps ∈ Finset.range preparation, (1 : ℝ≥0∞) :=
      Finset.sum_le_sum (fun steps _ => PMF.coe_le_one _ _)
    _ = _ := by simp

/-- Validation and physical tape preparation cost actual transitions before
the geometric retry blocks begin. -/
theorem expectedSteps_le_of_timeout_blocks_after {p : Program} {input : List Bool}
    (preparation block : Nat) [NeZero block] (ratio : ℝ≥0∞)
    (h : ∀ trials : Nat,
      timeoutProbability p input (preparation + trials * block) ≤ ratio ^ trials) :
    expectedSteps p input ≤ (preparation : ℝ≥0∞) +
      (block : ℝ≥0∞) * (1 - ratio)⁻¹ := by
  rw [← expectedStepsFrom_initial]
  apply expectedStepsFrom_le_of_timeout_blocks_after preparation block ratio
  intro trials
  rw [timeoutProbabilityFrom_initial]
  exact h trials

/-- A geometric bound on timeout at fixed-size inspection blocks gives an
expected bound on actual transitions. Post-halt inspection stutters are not
charged, because the tail sum counts only configurations still running. -/
theorem expectedSteps_le_of_timeout_blocks {p : Program} {input : List Bool}
    (block : Nat) [NeZero block] (ratio : ℝ≥0∞)
    (h : ∀ trials : Nat,
      timeoutProbability p input (trials * block) ≤ ratio ^ trials) :
    expectedSteps p input ≤ (block : ℝ≥0∞) * (1 - ratio)⁻¹ := by
  simpa using expectedSteps_le_of_timeout_blocks_after (p := p) (input := input)
    0 block ratio (fun trials => by simpa using h trials)

end Machine
