module

public import Foundation.Machine.LimitExecution
public import Foundation.Machine.Native.FinalHalt
public import Foundation.Machine.Native.SequenceControl
public import Foundation.Machine.Saved.FramedScalarSampler
public import Foundation.Machine.Saved.ScalarSamplerContinuationDistribution

/-!
# Semantics of framed scalar sampling with saved state
-/

public section

namespace Machine.SavedFramedScalarSampler

open scoped ENNReal

/-- The deterministic framed prefix hands its actual retained tapes to the
random sampler. Every finite source output probability is present after
the prefix and one charged outer halt; timeout probability cannot increase.
The prefix count is one actual trace count, independent of retry branches. -/
theorem finite_law_from_frame (n : Nat) (modulus generator : List Bool) (q : Nat)
    (hWidth : modulus.length = n + 3) (hPositive : q ≠ 0) (hFit : q < 2 ^ (n + 3)) :
    ∃ used : Nat, used ≤ SavedFramedScalarInput.validBudget n modulus generator ∧
      ∀ steps : Nat,
        timeoutProbabilityFrom program (Configuration.initial (scalarRequest n modulus generator q))
            (used + steps + 1) ≤
          timeoutProbabilityFrom ScalarSamplerContinuation.program
            (RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++
                none::(scalarRequest n modulus generator q).reverse.map some) q.bits) steps ∧
        ∀ bits : List Bool,
          ((evalConfigWithin ScalarSamplerContinuation.program
            (RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++
                none::(scalarRequest n modulus generator q).reverse.map some) q.bits) steps).map
              Configuration.output?) (some bits) ≤
          ((evalConfigWithin program (Configuration.initial (scalarRequest n modulus generator q))
            (used + steps + 1)).map Configuration.output?) (some bits) := by
  obtain ⟨prepared, used, hUsed, run, halted, input, output⟩ :=
    SavedFramedScalarInput.runs_valid n modulus generator q hWidth hPositive hFit
  let first := SavedFramedScalarInput.program
  let core := ScalarSamplerContinuation.program
  let entry := first.length + 1
  let pre := first.asSubroutine 0 entry
  let ret := pre.length + core.length + 1
  let canonical := RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++
    none::(scalarRequest n modulus generator q).reverse.map some) q.bits
  have firstLayout : program = Program.withSubroutine [] first
      (core.asSubroutine entry ret ++ [.halt]) entry := by
    simp [program, Program.followedBy, Program.withSubroutine, pre, ret, entry, first, core,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have coreLayout : program = Program.withSubroutine pre core [.halt] ret := by
    simp [program, Program.followedBy, Program.withSubroutine, pre, ret, entry, first, core,
      List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have firstClosed := Program.followedBy_control_closed
    ((((FramedExponentPreparation.program.followedBy GuardedCompiler.seekScratchInput).followedBy
      OutputColumnRewind.secondBoundaryToFirst).followedBy
        ScalarModulusPreparation.program.swapTapes).followedBy
        eraseOutputBlock) rewindBitstring
  have firstPc : (Configuration.initial (scalarRequest n modulus generator q)).pc <
    first.length := by
    simp [first, SavedFramedScalarInput.program, Program.followedBy, Configuration.initial]
  have prefixCall := run.evalConfigWithin_withSubroutine_halted_of_closed [] first
    (core.asSubroutine entry ret ++ [.halt]) entry firstPc rfl halted firstClosed
      SavedFramedScalarInput.no_randomBit
  have prefixEval : evalConfigWithin program
      (Configuration.initial (scalarRequest n modulus generator q)) used =
      PMF.pure (prepared.resumeAt entry) := by
    simpa only [← firstLayout, List.length_nil, Configuration.rebasePc, Nat.zero_add,
      Configuration.initial] using prefixCall
  have equivalent : (canonical.rebasePc pre.length).Equivalent (prepared.resumeAt entry) := by
    refine ⟨?_, rfl, input.symm, output.symm⟩
    simp [canonical, RejectionSampling.Saved.initial, Configuration.rebasePc,
      Configuration.resumeAt, pre, entry]
  have closed := Program.followedBy_control_closed RejectionSampling.program
    ScalarSamplePadding.program
  have corePc : canonical.pc < core.length := by
    simp [canonical, RejectionSampling.Saved.initial, core, ScalarSamplerContinuation.program,
      Program.followedBy]
  refine ⟨used, hUsed, ?_⟩
  intro steps
  have observed : (evalConfigWithin program
      (Configuration.initial (scalarRequest n modulus generator q)) (used + steps + 1)).map
        Configuration.output? =
      (evalConfigWithin program (canonical.rebasePc pre.length) (steps + 1)).map
        Configuration.output? := by
    rw [show used + steps + 1 = used + (steps + 1) by omega,
      evalConfigWithin_add, prefixEval, PMF.pure_bind]
    exact (equivalent.evalOutput program (steps + 1)).symm
  constructor
  · change ((evalConfigWithin program _ (used + steps + 1)).map Configuration.output?) none ≤ _
    rw [observed, coreLayout]
    exact Program.timeout_after_closed_call_le pre core canonical corePc rfl closed steps
  · intro bits
    rw [observed, coreLayout]
    exact Program.output_after_closed_call_le pre core canonical corePc rfl closed steps bits

/-- Exact eventual output law of the whole framed native program. Preparation,
random retries, physical fixed-width padding and the caller halt all execute
on the actual tapes; timeout mass is never conditionally renormalized. -/
theorem outputMass_from_frame (n : Nat) (modulus generator : List Bool) (q : Nat)
    [NeZero q] (hWidth : modulus.length = n + 3) (hTwo : 2 ≤ q) (hFit : q < 2 ^ (n + 3))
    (bits : List Bool) :
    outputMassFrom program (Configuration.initial (scalarRequest n modulus generator q)) bits =
      ((Foundation.Probability.uniform (Fin q)).map (fun a =>
          Binary.encode (n + 3) a.val)) bits := by
  obtain ⟨used, _, finite⟩ := finite_law_from_frame n modulus generator q hWidth (by omega) hFit
  apply outputMassFrom_eq_of_dominates
  intro output
  rw [← ScalarSamplerContinuation.Saved.outputMass_nat
    ((scalarRequest n modulus generator q).reverse.map some) (n + 3) q hTwo hFit output]
  unfold outputMassFrom
  apply iSup_le
  intro steps
  exact ((finite steps).2 output).trans (le_iSup (fun k =>
    ((evalConfigWithin program (Configuration.initial (scalarRequest n modulus generator q)) k).map
      Configuration.output?) (some output)) (used + steps + 1))

/-- The entire framed sampler has polynomial expected native transition
cost: deterministic preparation plus a linear sampling/padding allowance.
Unbounded rejection branches remain present in its operational semantics. -/
theorem expectedSteps_from_frame (n : Nat) (modulus generator : List Bool) (q : Nat)
    (hWidth : modulus.length = n + 3) (hTwo : 2 ≤ q) (hFit : q < 2 ^ (n + 3)) :
    expectedSteps program (scalarRequest n modulus generator q) ≤
      ((SavedFramedScalarInput.validBudget n modulus generator + 1 + 50 *
          (n + 4) : Nat) : ℝ≥0∞) := by
  obtain ⟨used, hUsed, finite⟩ := finite_law_from_frame n modulus generator q hWidth (by omega) hFit
  rw [← expectedStepsFrom_initial]
  have tailBound : (∑' steps : Nat, timeoutProbabilityFrom program
      (Configuration.initial (scalarRequest n modulus generator q)) (steps + (used + 1))) ≤
      expectedStepsFrom ScalarSamplerContinuation.program
        (RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++
            none::(scalarRequest n modulus generator q).reverse.map some) q.bits) := by
    apply ENNReal.tsum_le_tsum
    intro steps
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (finite steps).1
  have splitBound : expectedStepsFrom program (Configuration.initial
    (scalarRequest n modulus generator q)) ≤
      ((used + 1 : Nat) : ℝ≥0∞) + expectedStepsFrom ScalarSamplerContinuation.program
        (RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++
            none::(scalarRequest n modulus generator q).reverse.map some) q.bits) := by
    unfold expectedStepsFrom
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := used + 1)]
    apply add_le_add _ tailBound
    calc
      _ ≤ ∑ _steps ∈ Finset.range (used + 1), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum (fun steps _ => PMF.coe_le_one _ _)
      _ = _ := by simp
  calc
    _ ≤ ((used + 1 : Nat) : ℝ≥0∞) + ((50 * ((n + 3) + 1) : Nat) : ℝ≥0∞) :=
      splitBound.trans (add_le_add le_rfl
        (ScalarSamplerContinuation.Saved.expectedSteps_nat
          ((scalarRequest n modulus generator q).reverse.map some) (n + 3) q hTwo hFit))
    _ ≤ _ := by
      norm_cast
      omega

theorem almostSureHalts_from_frame (n : Nat) (modulus generator : List Bool) (q : Nat)
    (hWidth : modulus.length = n + 3) (hTwo : 2 ≤ q) (hFit : q < 2 ^ (n + 3)) :
    AlmostSureHalts program (scalarRequest n modulus generator q) := by
  apply almostSureHalts_of_expectedSteps_ne_top
  exact ne_of_lt ((expectedSteps_from_frame n modulus generator q hWidth hTwo hFit).trans_lt
    (ENNReal.natCast_lt_top _))

/-- The probability-one stopping certificate exposes the ordinary unbounded
machine evaluator directly as the fixed-width uniform scalar PMF. -/
theorem evalLimit_from_frame (n : Nat) (modulus generator : List Bool) (q : Nat)
    [NeZero q] (hWidth : modulus.length = n + 3) (hTwo : 2 ≤ q) (hFit : q < 2 ^ (n + 3)) :
    evalLimit program (scalarRequest n modulus generator q)
      (almostSureHalts_from_frame n modulus generator q hWidth hTwo hFit) =
      (Foundation.Probability.uniform (Fin q)).map (fun a => Binary.encode (n + 3) a.val) := by
  apply PMF.ext
  intro bits
  exact outputMass_from_frame n modulus generator q hWidth hTwo hFit bits

/-- The public fixed-width preparation allowance and sampling allowance form
one polynomial bound, including when the chosen modulus is small. -/
theorem expectedBudget_fixedWidth_polynomiallyBounded (modulus generator : Nat → Nat) :
    PolynomiallyBounded (fun n => SavedFramedScalarInput.validBudget n
      (Binary.encode (n + 3) (modulus n)) (Binary.encode (n + 3) (generator n)) +
        1 + 50 * (n + 4)) := by
  exact ((SavedFramedScalarInput.validBudget_fixedWidth_polynomiallyBounded modulus generator).add
    (PolynomiallyBounded.const 1)).add
      ((PolynomiallyBounded.const 50).mul
        (PolynomiallyBounded.id.add (PolynomiallyBounded.const 4)))

end Machine.SavedFramedScalarSampler
