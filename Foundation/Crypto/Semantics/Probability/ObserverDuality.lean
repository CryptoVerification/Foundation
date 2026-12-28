module

public import Foundation.Crypto.Semantics.Probability.Observation

/-!
# The observer characterization of total variation

Dual characterization of total variation on discrete laws. The
positive part of the mass difference determines a maximizing event.
Absolute summability follows from total mass, with no finiteness assumption
on the carrier. This is a statement about unrestricted semantic tests.
-/

@[expose] public section

namespace Foundation.Probability
open scoped ENNReal

noncomputable section
variable {A : Type}

namespace GeneralKernelVariation

private theorem real_sum (f : A → ℝ≥0∞) (h : ∑' a, f a ≠ ∞) :
    HasSum (fun a => (f a).toReal) (∑' a, f a).toReal := by
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h)]
  exact (ENNReal.summable_toReal h).hasSum

private theorem real_mass (p : PMF A) : HasSum (fun a => (p a).toReal) 1 := by
  simpa only [p.tsum_coe, ENNReal.toReal_one] using
    real_sum p (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

private theorem finite_event (p : PMF A) (e : A → Prop) : eventProb p e ≠ ∞ :=
  ne_of_lt ((eventProb_le_one p e).trans_lt ENNReal.one_lt_top)

private theorem event_mass (p : PMF A) (e : A → Prop) :
    HasSum (fun a => ({a | e a}.indicator p a).toReal) (eventProb p e).toReal := by
  rw [eventProb, PMF.toOuterMeasure_apply]
  apply real_sum
  rw [← PMF.toOuterMeasure_apply]
  exact finite_event p e

theorem event_attains (p q : PMF A) :
    ∃ e, probabilityGap (eventProb p e) (eventProb q e) = variation p q := by
  classical
  let e := fun a => (q a).toReal ≤ (p a).toReal
  refine ⟨e, le_antisymm (event_bound p q e) ?_⟩
  let δ := (eventProb p e).toReal - (eventProb q e).toReal
  have hit := (event_mass p e).sub (event_mass q e)
  have mass := (real_mass p).sub (real_mass q)
  have sum : HasSum (fun a => |(p a).toReal - (q a).toReal|) (2 * δ) := by
    have term : (fun a => |(p a).toReal - (q a).toReal|) =
        (fun a => 2 * (({a | e a}.indicator p a).toReal - ({a | e a}.indicator q a).toReal)
          - ((p a).toReal - (q a).toReal)) := by
      funext a
      by_cases h : e a
      · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr h),
          Set.indicator_of_mem (Set.mem_ofPred.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [Set.indicator_of_notMem (Set.notMem_ofPred_iff.mpr h),
          Set.indicator_of_notMem (Set.notMem_ofPred_iff.mpr h), ENNReal.toReal_zero,
          abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
        ring
    rw [term]
    simpa only [sub_self, sub_zero] using (hit.mul_left 2).sub mass
  rw [probabilityGap_eq_ofReal_abs _ _ (finite_event p e) (finite_event q e), variation,
    ← ENNReal.ofReal_tsum_of_nonneg (fun a => abs_nonneg _) sum.summable, sum.tsum_eq]
  change (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal |δ|
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * |δ|) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self δ])) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem observer_attains (p q : PMF A) : ∃ o, observerGap p q o = variation p q := by
  classical
  obtain ⟨e, he⟩ := event_attains p q
  let bit (a : A) : Bool := decide (e a)
  have law (p : PMF A) : eventProb (p.bind (Kernel.det bit)) (· = true) = eventProb p e := by
    change eventProb (p.map bit) (· = true) = _
    rw [eventProb_map]
    congr 1
    funext a
    simp [bit]
  exact ⟨Kernel.det bit, by rw [observerGap, law p, law q]; exact he⟩

theorem all_observers_iff (p q : PMF A) (ε : ℝ≥0∞) :
    ObserverBound (fun _ => True) p q ε ↔ variation p q ≤ ε := by
  constructor
  · intro h
    obtain ⟨o, ho⟩ := observer_attains p q
    exact ho ▸ h o trivial
  · exact fun h o _ => (all_observers_bound p q o trivial).trans h

end GeneralKernelVariation

namespace ObserverSpace

abbrev allTests (A : Type) : ObserverSpace := ⟨A, fun _ => True⟩

theorem unrestricted_obj (A : Type) : unrestricted.obj (Stoch.of A) = allTests A := rfl

theorem unrestricted_distance (p q : PMF A) :
    (allTests A).distance p q = GeneralKernelVariation.variation p q := by
  apply le_antisymm
  · exact (allTests A).distance_le_variation p q
  · apply (GeneralKernelVariation.all_observers_iff p q _).mp
    exact (allTests A).bound p q

end ObserverSpace

end
end Foundation.Probability
