module

public import Foundation.Isogeny.SQIsign.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Maximality of the starting order for the reduced trace and norm

Integrality of the four trace pairings places the element in the trace
dual. The reduced norm rules out the remaining p-denominators.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny Isogeny.Modulus

variable {p : Nat} [m : Modulus p]

private theorem divide (u v : ℤ) (h : (p : ℤ) ∣ u^2 + v^2) :
    (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h
  have hv : (v : ZMod p) = 0 := by
    by_contra e
    have eq : ((u : ZMod p) / (v : ZMod p))^2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ e), neg_one_mul]
      exact eq_neg_of_add_eq_zero_left h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one eq m.residue
  rw [hv, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] at h
  exact ⟨h, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv⟩

/-- Integral norm and trace pairings with the four specified basis vectors
already characterize membership. -/
theorem membership (x : B p) {n a b c d : ℤ} (hn : norm p x = n)
    (ha : 2 * x.re = a) (hb : -2 * x.imI = b)
    (hc : -x.imI - p * x.imJ = c) (hd : x.re - p * x.imK = d) : x ∈ order p := by
  have u : 2 * p * x.imJ = (b : ℚ) - 2*c := by linear_combination hb - 2*hc
  have v : 2 * p * x.imK = (a : ℚ) - 2*d := by linear_combination ha - 2*hd
  have eq : (b-2*c)^2 + (a-2*d)^2 = (p : ℤ) * (4*n - a^2 - b^2) := by
    have r : ((b : ℚ)-2*c)^2 + ((a : ℚ)-2*d)^2 = (p : ℚ) * (4*n - a^2 - b^2) := by
      rw [← u, ← v, ← ha, ← hb, ← hn]
      unfold norm
      ring
    exact_mod_cast r
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := divide _ _ (dvd_of_mul_right_eq _ eq.symm)
  have pos : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.prime.ne_zero
  have J : 2 * x.imJ = (j : ℚ) := by
    have e : (b : ℚ) - 2*c = p*j := by exact_mod_cast hj
    apply mul_left_cancel₀ pos
    rw [← mul_assoc, mul_comm (p : ℚ) 2, u, e]
  have K : 2 * x.imK = (k : ℚ) := by
    have e : (a : ℚ) - 2*d = p*k := by exact_mod_cast hk
    apply mul_left_cancel₀ pos
    rw [← mul_assoc, mul_comm (p : ℚ) 2, v, e]
  obtain ⟨t, ht⟩ := Nat.odd_iff.mpr (show p % 2 = 1 by have := m.residue; omega)
  have r : (p : ℚ) = 2 * t + 1 := by exact_mod_cast ht
  refine ⟨(d + t*k, -c - (t+1)*j, j, k), ?_⟩
  ext <;> simp only [embed] <;> push_cast
  · rw [← K, ← hd]
    linear_combination -x.imK * r
  · rw [← J, ← hc]
    linear_combination x.imJ * r
  · linear_combination -J/2
  · linear_combination -K/2

/-- There is no larger subring of B with integral reduced trace and norm. -/
theorem maximal (R : Subring (B p)) (extend : order p ≤ R)
    (integral : ∀ x ∈ R, ∃ n t : ℤ, norm p x = n ∧ 2 * x.re = t) : R = order p := by
  apply le_antisymm _ extend
  intro x hx
  have tr (v : Coeff) : ∃ t : ℤ, 2 * (embed p v * x).re = t := by
    obtain ⟨_, t, _, ht⟩ := integral _ (R.mul_mem (extend (show embed p v ∈ order p from
      ⟨v,rfl⟩)) hx)
    exact ⟨t,ht⟩
  obtain ⟨n,a,hn,ha⟩ := integral _ hx
  obtain ⟨b,hb⟩ := tr (0,1,0,0)
  obtain ⟨c,hc⟩ := tr (0,0,1,0)
  obtain ⟨d,hd⟩ := tr (0,0,0,1)
  refine membership x hn ha (b := b) (c := c) (d := d) ?_ ?_ ?_
  · simp [embed] at hb
    linear_combination hb
  · simp [embed] at hc
    linear_combination hc
  · simp [embed] at hd
    linear_combination hd

end SQIsign.Quat
