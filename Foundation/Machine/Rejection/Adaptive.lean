module

public import Foundation.Machine.Rejection.Approximation
public import Foundation.Machine.TruncatedAdaptive

/-!
# Adaptive calls to a rejection sampler

Adaptive calls to the same physical program. The next modulus and
allowance may be chosen after seeing all earlier successful outputs.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling
open Foundation.Probability Machine.TruncatedExecution
open scoped ENNReal

variable {S : Type*} (q trials : S → Nat) (record : S → List Bool → S)

noncomputable def realStep (s : S) : PMF (Option S) :=
  (sample (q s) (trials s)).map (Option.map (record s))

noncomputable def idealStep (s : S) : PMF S :=
  (exactLaw (q s).bits).map (record s)

/-- A conditional bound on the actual draw at a particular history. -/
theorem step_bound (s : S) (r : Nat) (hq : q s ≠ 0) (hr : r ≤ trials s) :
    Agrees (realStep q trials record s) (idealStep q record s) ∧
    realStep q trials record s none ≤ (1 / 2 : ℝ≥0∞) ^ r := by
  let : NeZero (q s) := ⟨hq⟩
  refine ⟨(sample_agrees (q s) (trials s)).map (record s), ?_⟩
  rw [realStep, map_failure]
  exact (sample_failure (q s) (trials s)).trans
    (pow_le_pow_right_of_le_one' (by norm_num) hr)

/-- Bound the entire failure mass and the observer gap by the sum of
conditional bounds. The preconditions concern only reachable states. -/
theorem adaptive_bound (start : S) (k r : Nat)
    (valid : ∀ s, Reachable (idealStep q record) start s → q s ≠ 0 ∧ r ≤ trials s) :
    let real := calls (realStep q trials record) k start
    let ideal := idealCalls (idealStep q record) k start
    let loss := (k : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ r
    real none ≤ loss ∧ ObserverBound (fun _ => True) real (ideal.map some) loss := by
  have each := fun s hs =>
    step_bound q trials record s r (valid s hs).1 (valid s hs).2
  obtain ⟨hc, hb⟩ := adaptive _ _ start _ each k start .initial
  exact ⟨hb, fun D hD => (hc.observers D hD).trans hb⟩

end Machine.BoundedRejectionSampling
