module

public import Foundation.Probability.Kernel
public import Mathlib.Probability.Distributions.Uniform

/-!
# Discrete probability distributions

Discrete computations are states of the PMF Kleisli category. Composition samples the second law
conditional on the first result. Independent sampling is the tensor of two kernels.  The finite
sampling API requires a nonempty finite type; no sampling operation is attached to the algebraic
DDH parameters.
-/

@[expose] public section

namespace Foundation.Probability

open scoped ENNReal

/-- A state, represented by its law at the unique input. -/
abbrev ProbComp (α : Type*) := PMF α

/-- Uniform sampling from a nonempty finite type. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : ProbComp α :=
  PMF.uniformOfFintype α

/-- Only the branches in the support of the first law can affect the composite law. -/
theorem bind_congr_of_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g :=
  congrFun (Kernel.seq_congr_of_support (Kernel.state p) f g (fun _ => h)) ()

/-- Observations that agree on all reachable outcomes have the same distribution. -/
theorem map_congr_of_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  bind_congr_of_support p (PMF.pure ∘ f) (PMF.pure ∘ g) fun a ha =>
    congrArg PMF.pure (h a ha)

/-- A fair challenge bit. -/
noncomputable def sampleBit : ProbComp Bool := uniform Bool

/-- The probability of a result satisfying an event. -/
noncomputable def eventProb {α : Type*} (p : ProbComp α) (event : α → Prop) : ℝ≥0∞ :=
  p.toOuterMeasure {a | event a}

/-- An impossible event has zero probability under every law. -/
@[simp] theorem eventProb_false {α : Type*} (p : ProbComp α) :
    eventProb p (fun _ => False) = 0 :=
  p.toOuterMeasure.empty

open scoped Classical in
/-- A deterministic result satisfies an event with probability zero or one. -/
theorem eventProb_pure {α : Type*} (x : α) (event : α → Prop) :
    eventProb (PMF.pure x) event = if event x then 1 else 0 :=
  PMF.toOuterMeasure_pure_apply x {a | event a}

/-- Evaluating the indicator after the state gives the original event
probability. Keep the concrete normal form for downstream measure rewrites. -/
theorem eventProb_eq_wp {α : Type*} (p : ProbComp α) (event : α → Prop) :
    eventProb p event = Kernel.wp (Kernel.state p) ({a | event a}.indicator fun _ => 1) () :=
  congrFun (Kernel.test_eq_wp (Kernel.state p) event) ()

/-- Nonnegative absolute difference, expressed without signed subtraction in `ℝ≥0∞`. -/
noncomputable def probabilityGap (p q : ℝ≥0∞) : ℝ≥0∞ := max (p - q) (q - p)

namespace probabilityGap

theorem comm (p q : ℝ≥0∞) : probabilityGap p q = probabilityGap q p :=
  max_comm _ _

@[simp] theorem self (p : ℝ≥0∞) : probabilityGap p p = 0 := by
  simp [probabilityGap]

@[simp] theorem eq_zero_iff {p q : ℝ≥0∞} : probabilityGap p q = 0 ↔ p = q := by
  constructor
  · intro h
    apply le_antisymm
    · exact tsub_eq_zero_iff_le.mp (bot_unique ((le_max_left (p - q) (q - p)).trans_eq h))
    · exact tsub_eq_zero_iff_le.mp (bot_unique ((le_max_right (p - q) (q - p)).trans_eq h))
  · rintro rfl
    exact self _

/-- The cost of going through an intermediate distribution bounds the direct gap. -/
theorem triangle (p q r : ℝ≥0∞) :
    probabilityGap p r ≤ probabilityGap p q + probabilityGap q r := by
  apply max_le
  · exact (tsub_le_tsub_add_tsub (a := p) (b := q) (c := r)).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · calc
      r - p ≤ (r - q) + (q - p) := tsub_le_tsub_add_tsub
      _ ≤ probabilityGap q r + probabilityGap p q :=
        add_le_add (le_max_right _ _) (le_max_right _ _)
      _ = probabilityGap p q + probabilityGap q r := add_comm _ _

end probabilityGap

/-- Binary guessing advantage is `|Pr[win] - 1/2|` (without a factor of two). -/
noncomputable def guessingAdvantage (success : ℝ≥0∞) : ℝ≥0∞ :=
  probabilityGap success (1 / 2)

end Foundation.Probability
