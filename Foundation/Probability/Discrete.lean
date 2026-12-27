import Mathlib.Probability.Distributions.Uniform
import Foundation.Probability.Kernel

/-! Discrete computations are states of the PMF Kleisli category.
Composition samples the second law conditional on the first result.
Independent sampling is the tensor of two kernels.  The finite sampling API
requires a nonempty finite type; no sampling operation is attached to the
algebraic DDH parameters. -/

namespace Foundation.Probability

open scoped ENNReal

/-- A state, represented by its law at the unique input. -/
abbrev ProbComp (α : Type*) := PMF α

/-- Uniform sampling from a nonempty finite type. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : ProbComp α :=
  PMF.uniformOfFintype α

/-- A fair challenge bit. -/
noncomputable def sampleBit : ProbComp Bool := uniform Bool

/-- The probability of a result satisfying an event. -/
noncomputable def eventProb {α : Type*} (p : ProbComp α) (event : α → Prop) : ℝ≥0∞ :=
  p.toOuterMeasure {a | event a}

/-- Evaluating the indicator after the state gives the original event
probability. Keep the concrete normal form for downstream measure rewrites. -/
theorem eventProb_eq_wp {α : Type*} (p : ProbComp α) (event : α → Prop) :
    eventProb p event = Kernel.wp (Kernel.state p) ({a | event a}.indicator fun _ => 1) () :=
  congrFun (Kernel.test_eq_wp (Kernel.state p) event) ()

/-- Nonnegative absolute difference, expressed without signed subtraction in `ℝ≥0∞`. -/
noncomputable def probabilityGap (p q : ℝ≥0∞) : ℝ≥0∞ := max (p - q) (q - p)

/-- Binary guessing advantage is `|Pr[win] - 1/2|` (without a factor of two). -/
noncomputable def guessingAdvantage (success : ℝ≥0∞) : ℝ≥0∞ :=
  probabilityGap success (1 / 2)

end Foundation.Probability
