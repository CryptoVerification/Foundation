module

public import Foundation.Machine.BoundedRejectionSemantics
public import Foundation.Machine.TruncatedExecution

/-!
# Approximation by bounded rejection sampling

The physically bounded code and the original expected-time sampler
agree on successes. Both laws include their actual probability masses.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling
open Foundation.Probability Machine.TruncatedExecution
open scoped ENNReal

/-- The old, almost surely halting program, run to its limit. -/
noncomputable def exactLaw (bits : List Bool) : PMF (List Bool) :=
  evalLimit RejectionSampling.program bits
    (RejectionSampling.expectedPolynomialTime.almostSureHalts bits)

private theorem candidate_complete (leading : List Bool) (hn : leading ≠ []) :
    let bits := leading ++ [true]
    (RejectionSampling.candidateTrial bits).bind (complete (exactLaw bits)) = exactLaw bits := by
  intro bits
  let p := RejectionSampling.candidateTrial bits
  have lt : p none < 1 :=
    (RejectionSampling.candidateTrial_none_le_half leading).trans_lt (by norm_num)
  ext x
  rw [complete_apply]
  have cancel : (1 - p none) * exactLaw bits x = p (some x) := by
    have hg : exactLaw bits x = p (some x) * (1 - p none)⁻¹ :=
      RejectionSampling.outputMass_geometric leading hn x
    rw [hg, mul_left_comm, ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_iff_lt.mpr lt))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one]
  change p none * exactLaw bits x + p (some x) = _
  rw [← cancel, ← add_mul, add_tsub_cancel_of_le lt.le, one_mul]

private theorem trials_complete (leading : List Bool) (hn : leading ≠ []) (r : Nat) :
    let bits := leading ++ [true]
    (RejectionSampling.trialWeights bits r).bind (complete (exactLaw bits)) = exactLaw bits := by
  intro bits
  induction r with
  | zero => rw [RejectionSampling.trialWeights, PMF.pure_bind]; rfl
  | succ r ih =>
    rw [RejectionSampling.trialWeights, PMF.bind_bind]
    refine Eq.trans ?_ (candidate_complete leading hn)
    apply congrArg (PMF.bind _)
    funext out
    cases out with
    | none => exact ih
    | some x => rw [PMF.pure_bind]

theorem outcomes_complete (r : Nat) (leading : List Bool) :
    let bits := leading ++ [true]
    (outcomes r bits).bind (complete (exactLaw bits)) = exactLaw bits := by
  dsimp only
  cases r with
  | zero => rw [zero_trials, PMF.pure_bind]; rfl
  | succ r =>
    cases leading with
    | nil =>
      rw [List.nil_append, modulus_one, PMF.pure_bind]
      exact RejectionSampling.evalLimit_one.symm
    | cons b l =>
      simp only [outcomes, List.cons_append, List.cons.injEq, List.append_eq_nil_iff,
        reduceCtorEq, and_false, false_and, if_false]
      exact trials_complete (b::l) (by simp) _

theorem failure_bound (r : Nat) (leading : List Bool) :
    outcomes r (leading ++ [true]) none ≤ (1 / 2 : ℝ≥0∞) ^ r := by
  unfold outcomes
  split
  · simp
  · rw [RejectionSampling.trialWeights_none]
    exact pow_le_pow_left' (RejectionSampling.candidateTrial_none_le_half leading) r

/-- Discard the evaluator tag only after proving that no timeout can occur.
The empty halted tape is the explicit failure signal. -/
def decodeOutput : Option (List Bool) → Option (List Bool)
  | none => none
  | some [] => none
  | some (b::bs) => some (b::bs)

/-- A view of the actual finite execution with failure visible to observers. -/
noncomputable def sample (q r : Nat) : PMF (Option (List Bool)) :=
  let raw := input r q.bits
  (evalWithin program raw (budget raw.length)).map decodeOutput

theorem uniformLaw (q : Nat) [NeZero q] :
    exactLaw q.bits = (uniform (Fin q)).map (fun a => Binary.encode q.bits.length a.val) :=
  RejectionSampling.evalLimit_nat q

theorem sample_eq (q r : Nat) [NeZero q] : sample q r = outcomes r q.bits := by
  obtain ⟨leading, he⟩ := Binary.nat_bits_canonical q (NeZero.ne q)
  have h : Agrees (outcomes r q.bits) (exactLaw q.bits) := by
    rw [he]
    exact Agrees.of_complete (outcomes_complete r leading)
  have hr : evalWithin program (input r q.bits) (budget (input r q.bits).length) =
      (outcomes r q.bits).map encodeResult := by rw [he]; exact eval_valid r leading
  unfold sample
  dsimp only
  rw [hr, PMF.map_comp]
  refine Eq.trans ?_ (PMF.map_id (outcomes r q.bits))
  apply bind_congr_of_support
  intro x hx
  cases x with
  | none => rfl
  | some xs =>
    have hs := h.support hx
    rw [uniformLaw] at hs
    obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff ..).mp hs
    have len : xs.length = q.bits.length := by rw [← ha, Binary.encode_length]
    cases xs with
    | nil => simp [he] at len
    | cons => rfl

theorem sample_failure (q r : Nat) [NeZero q] :
    sample q r none ≤ (1 / 2 : ℝ≥0∞) ^ r := by
  obtain ⟨leading, he⟩ := Binary.nat_bits_canonical q (NeZero.ne q)
  rw [sample_eq, he]
  exact failure_bound r leading

/-- Equality of the completed law also gives the exact mass of each success.
No conditioning on the event of termination or success is used. -/
theorem sample_complete (q r : Nat) [NeZero q] :
    (sample q r).bind (complete (exactLaw q.bits)) = exactLaw q.bits := by
  obtain ⟨leading, he⟩ := Binary.nat_bits_canonical q (NeZero.ne q)
  rw [sample_eq, he]
  exact outcomes_complete r leading

theorem sample_agrees (q r : Nat) [NeZero q] :
    Agrees (sample q r) (exactLaw q.bits) :=
  Agrees.of_complete (sample_complete q r)

theorem sample_gap (q r : Nat) [NeZero q] {β : Type*}
    (D : Option (List Bool) → PMF β) (E : β → Prop) :
    probabilityGap (eventProb ((sample q r).bind D) E)
      (eventProb (((exactLaw q.bits).map some).bind D) E) ≤ (1 / 2 : ℝ≥0∞) ^ r :=
  ((sample_agrees q r).gap D E).trans (sample_failure q r)

theorem uniform_observers (q r : Nat) [NeZero q] :
    ObserverBound (fun _ => True) (sample q r)
      ((uniform (Fin q)).map (fun a => some (Binary.encode q.bits.length a.val)))
      ((1 / 2 : ℝ≥0∞) ^ r) := by
  intro D _
  have h := sample_gap q r D (· = true)
  rw [uniformLaw, PMF.map_comp] at h
  exact h

end Machine.BoundedRejectionSampling
