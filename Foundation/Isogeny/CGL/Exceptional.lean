module

public import Foundation.Isogeny.CGL.Hasse
public import Foundation.Isogeny.CGL.Walk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The exceptional vertices are absent for p ≡ 1 modulo 12

The coefficients for j = 0 and j = 1728 reduce to a single binomial
coefficient. It is nonzero modulo p, ruling out a supersingular trace.
-/

@[expose] public section

namespace CGL

open Polynomial Finset

variable {F : Type} [Field F]

private theorem factorial_ne {n : Nat} (h : n < ringChar F) : (n.factorial : F) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (by omega))
    exact fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) h ((ringChar.spec F _).mp e)

private theorem choose_ne {n i : Nat} (h : n < ringChar F) (hi : i ≤ n) :
    (n.choose i : F) ≠ 0 := by
  intro e
  apply factorial_ne h
  rw [← Nat.choose_mul_factorial_mul_factorial hi, Nat.cast_mul, Nat.cast_mul, e,
    zero_mul, zero_mul]

private theorem binomial {d n i : Nat} (hd : 0 < d) (h : n < ringChar F)
    (hi : i ≤ n) {c : F} (hc : c ≠ 0) :
    ((X ^ d + C c) ^ n).coeff (d * i) ≠ 0 := by
  rw [add_pow, finsetSum_coeff]
  simp only [← pow_mul, ← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow]
  rw [sum_eq_single i]
  · rw [if_pos rfl, one_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) (choose_ne h hi)
  · intro j _ hj
    have ne : d * i ≠ d * j := fun he => hj (Nat.eq_of_mul_eq_mul_left hd he.symm)
    rw [if_neg ne, zero_mul, zero_mul]
  · exact fun he => False.elim (he (mem_range.mpr (by omega)))

variable [Fintype F] [DecidableEq F] {E : Curve F} {k : Nat}

theorem Valid.coeff (v : Valid E) {n : Nat} (hp : ringChar F = 2 * n + 1)
    (hq : Fintype.card F = ringChar F ^ 2) (f : F[X]) (t : F) (hf : f.natDegree ≤ 3)
    (eval : ∀ x, f.eval x = E.rhs (x + t)) : (f ^ n).coeff (2 * n) = 0 := by
  have ht := (CharP.intCast_eq_zero_iff F (ringChar F) E.trace).mpr v.2
  rw [trace_norm E hp hq f t hf eval] at ht
  by_contra hn
  exact mul_ne_zero hn (pow_ne_zero _ hn) ht

private theorem not_zero (v : Valid E) (hp : ringChar F = 12 * k + 1)
    (hq : Fintype.card F = ringChar F ^ 2) : E.a ≠ 0 := by
  intro e
  have h := v.coeff (n := 6 * k) (by omega) hq (X * (X ^ 2 + C E.b)) 0
    (natDegree_mul_le.trans (by
      rw [natDegree_X]
      have h := natDegree_add_le (X ^ 2) (C E.b)
      rw [natDegree_X_pow, natDegree_C] at h
      omega)) (by intro x; simp [Curve.rhs, e])
  rw [mul_pow, two_mul, coeff_X_pow_mul, show 6 * k = 2 * (3 * k) by omega] at h
  exact binomial (d := 2) (n := 6 * k) (i := 3 * k) (by decide) (by omega) (by omega)
    v.1.1 (by rw [show 6 * k = 2 * (3 * k) by omega]; exact h)

theorem Valid.generic (v : Valid E) (modulus : ringChar F % 12 = 1)
    (hq : Fintype.card F = ringChar F ^ 2) : E.Generic := by
  let k := ringChar F / 12
  have hp : ringChar F = 12 * k + 1 := by unfold k; omega
  have h3 : (3 : F) ≠ 0 := by
    have ne := CharP.char_ne_one F (ringChar F)
    change ((3 : Nat) : F) ≠ 0
    rw [Ne, ringChar.spec]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have ha := not_zero v hp hq
  refine ⟨ha, ?_, ?_⟩
  · intro e
    have hb : E.b = E.a ^ 2 / 3 := by
      rw [eq_div_iff h3]
      linear_combination -e
    let t := -E.a / 3
    have ht : E.rhs t ≠ 0 := by
      have eq : E.rhs t = t ^ 3 := by
        rw [Curve.rhs, hb]
        unfold t
        field_simp
        ring
      rw [eq]
      exact pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr ha) h3)
    have h := v.coeff (n := 6 * k) (by omega) hq (X ^ 3 + C (E.rhs t)) t
      (natDegree_add_le_of_degree_le (by rw [natDegree_X_pow]) (by simp)) (by
        intro x
        simp only [eval_add, eval_pow, eval_X, eval_C, Curve.rhs, hb, t]
        field_simp
        ring)
    apply binomial (d := 3) (n := 6 * k) (i := 4 * k) (by decide) (by omega) (by omega) ht
    rwa [show 3 * (4 * k) = 2 * (6 * k) by omega]
  · intro e
    have odd : ringChar F ≠ 2 := by omega
    let t := -E.a / 3
    have h : E.Roots t (-E.a - t) := by
      apply Curve.roots
      unfold t
      field_simp
      linear_combination -e
    have ok : Valid (E.mark t) :=
      ⟨h.regular v.1, by rw [E.mark_trace odd h]; exact v.2⟩
    apply not_zero ok hp hq
    simp only [Curve.mark, t]
    field_simp
    ring

theorem Valid.nonexceptional (v : Valid E) (modulus : ringChar F % 12 = 1)
    (hq : Fintype.card F = ringChar F ^ 2) : E.digest ≠ 0 ∧ E.digest ≠ 1728 := by
  obtain ⟨ha, hb, hc⟩ := v.generic modulus hq
  have odd : (2 : F) ≠ 0 := Ring.two_ne_zero (by omega)
  have hd := sub_ne_zero.mpr (E.dart_ne v.1)
  have e : E.digest - 1728 =
      64 * E.dart * (2 * E.dart - 9) ^ 2 / (E.dart - 4) := by
    rw [Curve.digest, vertex]
    field_simp
    ring
  constructor
  · have hn : E.dart - 3 ≠ 0 := fun he =>
      hb (sub_eq_zero.mpr ((div_eq_iff v.1.1).mp (sub_eq_zero.mp he)))
    rw [Curve.digest, vertex, show (256 : F) = 2 ^ 8 by ring]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ odd) (pow_ne_zero _ hn)) hd
  · have hn : 2 * E.dart - 9 ≠ 0 := by
      rw [Curve.dart, ← mul_div_assoc]
      exact fun he => hc (sub_eq_zero.mpr ((div_eq_iff v.1.1).mp (sub_eq_zero.mp he)))
    apply sub_ne_zero.mp
    rw [e, show (64 : F) = 2 ^ 6 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ odd)
      (div_ne_zero (pow_ne_zero _ ha) v.1.1)) (pow_ne_zero _ hn)) hd

/-- An explicit public root enumeration suffices if the residual quadratic
splits over the field for all eligible inputs. -/
theorem of_splitting (modulus : ringChar F % 12 = 1)
    (hq : Fintype.card F = ringChar F ^ 2) (order : List F) (full : ∀ x, x ∈ order)
    (split : ∀ E : Curve F, Valid E → ∃ r, r ^ 2 + E.a * r + E.b = 0) :
    Parameters (search order) :=
  ⟨by omega, hq, fun _ v => v.nonexceptional modulus hq, fun E v =>
    search_root order full E (split E v)⟩

end CGL
