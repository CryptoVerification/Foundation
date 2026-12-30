module

public import Foundation.Isogeny.SQIsign.Trial

/-!
# Independent retries of the direct ideal conversion

The input law is arbitrary. The failure and per-output masses account
for the iteration cap, and retain collisions under primitive reduction.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny
open scoped ENNReal

abbrev Output := Coeff × Nat × ℤ × ℤ

noncomputable def retry (μ : PMF (Option Output)) : Nat → PMF (Option Output)
  | 0 => PMF.pure none
  | k+1 => μ.bind fun
    | none => retry μ k
    | some w => PMF.pure (some w)

theorem retry_failure (μ : PMF (Option Output)) (k : Nat) :
    retry μ k none = μ none ^ k := by
  induction k with
  | zero => simp [retry]
  | succ k ih =>
    rw [retry, PMF.bind_apply, tsum_eq_single none]
    · rw [pow_succ', ← ih]
    · rintro (_|w) h
      · exact (h rfl).elim
      · simp

theorem retry_mass (μ : PMF (Option Output)) (w : Output) (k : Nat) :
    retry μ k (some w) = (∑ j ∈ Finset.range k, μ none ^ j) * μ (some w) := by
  induction k with
  | zero => simp [retry]
  | succ k ih =>
    rw [retry, PMF.bind_apply]
    let f : Option Output → PMF (Option Output)
      | none => retry μ k
      | some z => PMF.pure (some z)
    have step (z : Option Output) :
        μ z * f z (some w) =
          (if z = none then μ none * retry μ k (some w) else 0) +
          (if z = some w then μ (some w) else 0) := by
      cases z with
      | none => simp [f]
      | some a =>
        by_cases e : a = w
        · simp [f,e]
        · simp [f,e,Ne.symm e]
    change (∑' z, μ z * f z (some w)) = _
    simp_rw [step]
    rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq, ih, Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero, add_mul, one_mul, mul_assoc]

variable {p n M : Nat}

/-- Even when normalization is many-to-one, a supported result has
a concrete witness from the original draw. -/
theorem retry_witness (μ : PMF Coeff) (k : Nat) (w : Output)
    (h : some w ∈ (retry (μ.map (trial p n M)) k).support) :
    ∃ v ∈ μ.support, trial p n M v = some w := by
  apply (PMF.mem_support_map_iff _ _ _).mp
  rw [PMF.mem_support_iff] at h ⊢
  intro e
  rw [retry_mass, e, mul_zero] at h
  exact h rfl

end SQIsign.Quat
