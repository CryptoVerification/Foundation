module

public import Foundation.Machine.ExpectedExecution
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Logic.Equiv.Option

/-!
# Expectations over machine configurations
-/

@[expose] public section

namespace Machine

open scoped ENNReal

/-- Timeout probability from retained physical tapes, rather than a fresh
input load. The evaluator and its charged transitions are unchanged. -/
noncomputable def timeoutProbabilityFrom (p : Program) (start : Configuration)
    (steps : Nat) : ℝ≥0∞ := ((evalConfigWithin p start steps).map Configuration.output?) none

/-- The usual halting-time tail sum from an arbitrary retained configuration.
This permits caller data and head positions to remain on the tapes. -/
noncomputable def expectedStepsFrom (p : Program) (start : Configuration) : ℝ≥0∞ :=
  ∑' steps : Nat, timeoutProbabilityFrom p start steps

theorem timeoutProbabilityFrom_initial (p : Program) (input : List Bool) (steps : Nat) :
    timeoutProbabilityFrom p (Configuration.initial input) steps =
      timeoutProbability p input steps :=
  ((evalWithin p input steps).toOuterMeasure_apply_singleton none).symm

theorem expectedStepsFrom_initial (p : Program) (input : List Bool) :
    expectedStepsFrom p (Configuration.initial input) = expectedSteps p input := by
  simp only [expectedStepsFrom, expectedSteps, timeoutProbabilityFrom_initial]

/-- A halted branch keeps its output at every later horizon. -/
theorem evalConfigWithin_output_monotone (p : Program) (start : Configuration) (bits : List Bool) :
    Monotone (fun steps => ((evalConfigWithin p start steps).map Configuration.output?)
      (some bits)) := by
  classical
  apply monotone_nat_of_le_succ
  intro steps
  rw [evalConfigWithin, PMF.map_apply, PMF.map_bind, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro c
  by_cases h : some bits = Configuration.output? c
  · have hc : c.halted = true := by cases hh : c.halted <;> simp_all [Configuration.output?]
    have hs : stepPMF p c = PMF.pure c := by simp [stepPMF, next, hc]
    rw [hs, PMF.pure_map]
    simp [h]
  · rw [if_neg h]
    exact bot_le

/-- The halted outputs and the remaining running branches account for all probability. -/
theorem evalConfigWithin_output_mass (p : Program) (start : Configuration) (steps : Nat) :
    (∑' bits, ((evalConfigWithin p start steps).map Configuration.output?) (some bits)) +
      timeoutProbabilityFrom p start steps = 1 := by
  have h := (Equiv.optionEquivSumPUnit.{0, 0} (List Bool)).symm.tsum_eq
    (fun value => ((evalConfigWithin p start steps).map Configuration.output?) value)
  have h' := h.trans (PMF.tsum_coe _)
  rw [ENNReal.summable.tsum_sum ENNReal.summable] at h'
  simpa [timeoutProbabilityFrom] using h'

theorem timeoutProbabilityFrom_antitone (p : Program) (start : Configuration) :
    Antitone (timeoutProbabilityFrom p start) := by
  have hMass (steps : Nat) : timeoutProbabilityFrom p start steps =
      1 - ∑' bits, ((evalConfigWithin p start steps).map Configuration.output?) (some bits) := by
    apply ENNReal.eq_sub_of_add_eq
    · exact ne_of_lt ((le_add_right le_rfl).trans_lt (by rw [evalConfigWithin_output_mass]; simp))
    · simpa [add_comm] using evalConfigWithin_output_mass p start steps
  intro i j hij
  rw [hMass i, hMass j]
  exact tsub_le_tsub_left
    (ENNReal.tsum_le_tsum (fun bits => evalConfigWithin_output_monotone p start bits hij)) 1

/-- Unrenormalized eventual output probability from retained physical tapes. -/
noncomputable def outputMassFrom (p : Program) (start : Configuration) (bits : List Bool) : ℝ≥0∞ :=
  ⨆ steps : Nat, ((evalConfigWithin p start steps).map Configuration.output?) (some bits)

/-- The sum of eventual probabilities is the limit of the finite output masses. -/
theorem outputMassFrom_tsum (p : Program) (start : Configuration) :
    (∑' bits, outputMassFrom p start bits) =
      ⨆ steps : Nat, ∑' bits, ((evalConfigWithin p start steps).map Configuration.output?)
        (some bits) := by
  unfold outputMassFrom
  rw [ENNReal.tsum_eq_iSup_sum]
  simp_rw [ENNReal.finsetSum_iSup_of_monotone (evalConfigWithin_output_monotone p start)]
  rw [iSup_comm]
  simp_rw [← ENNReal.tsum_eq_iSup_sum]

theorem outputMassFrom_tsum_le_one (p : Program) (start : Configuration) :
    (∑' bits, outputMassFrom p start bits) ≤ 1 := by
  rw [outputMassFrom_tsum]
  apply iSup_le
  intro steps
  exact (le_add_right le_rfl).trans (le_of_eq (evalConfigWithin_output_mass p start steps))

/-- A normalized proposed law whose every output probability is present in
native execution already identifies that execution exactly. This uses the
operational mass bound, not conditional renormalization of timeouts. -/
theorem outputMassFrom_eq_of_dominates (p : Program) (start : Configuration)
    (law : PMF (List Bool)) (h : ∀ bits, law bits ≤ outputMassFrom p start bits) :
    ∀ bits, outputMassFrom p start bits = law bits := by
  classical
  intro bits
  have splitMass (f : List Bool → ℝ≥0∞) :
      (∑' other, f other) = f bits + ∑' other, if other = bits then 0 else f other := by
    apply (ENNReal.tsum_eq_add_tsum_ite (f := f) bits).trans
    congr 1
    apply tsum_congr
    intro other
    by_cases hSame : other = bits <;> simp [hSame]
  apply le_antisymm _ (h bits)
  let remainder := ∑' other, if other = bits then (0 : ℝ≥0∞) else law other
  have hRemainder : remainder ≠ ∞ := by
    apply ne_of_lt
    calc
      remainder ≤ ∑' other, law other := ENNReal.tsum_le_tsum (fun other => by split_ifs <;> simp)
      _ = 1 := PMF.tsum_coe law
      _ < ∞ := by simp
  apply ENNReal.le_of_add_le_add_right hRemainder
  calc
    outputMassFrom p start bits + remainder ≤ outputMassFrom p start bits +
        ∑' other, if other = bits then 0 else outputMassFrom p start other := by
      apply add_le_add le_rfl
      apply ENNReal.tsum_le_tsum
      intro other
      split_ifs <;> simp [h other]
    _ = ∑' other, outputMassFrom p start other := by
      exact (splitMass (outputMassFrom p start)).symm
    _ ≤ 1 := outputMassFrom_tsum_le_one p start
    _ = law bits + remainder := by
      exact (PMF.tsum_coe law).symm.trans (splitMass (fun other => law other))

end Machine
