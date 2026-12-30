module

public import Foundation.Isogeny.CGL.Trace
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Hasse invariant over a quadratic finite field

For p = 2n+1 the trace modulo p is the norm of the coefficient of X^(2n)
in the nth power of the cubic. This turns trace divisibility into an
algebraic test on the two public coefficients.
-/

@[expose] public section

namespace CGL

open Polynomial Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem field_sum {d : Nat} (hd : d < 2 * (Fintype.card F - 1)) :
    (∑ x : F, x ^ d) = if d = Fintype.card F - 1 then -1 else 0 := by
  have hq := Fintype.one_lt_card (α := F)
  split
  next eq =>
    subst d
    have aux (x : F) : x ^ (Fintype.card F - 1) =
        1 - (if x = 0 then 1 else 0) := by
      by_cases hx : x = 0
      · simp [hx, zero_pow (by omega : Fintype.card F - 1 ≠ 0)]
      · simp [hx, FiniteField.pow_card_sub_one_eq_one x hx]
    simp [aux, Finset.sum_sub_distrib]
  next ne =>
    by_cases lt : d < Fintype.card F - 1
    · exact FiniteField.sum_pow_lt_card_sub_one F d lt
    have aux (x : F) : x ^ d = x ^ (d - Fintype.card F + 1) := by
      conv_lhs => rw [show d = d - Fintype.card F + Fintype.card F by omega]
      rw [pow_add, FiniteField.pow_card, pow_succ]
    simp_rw [aux]
    exact FiniteField.sum_pow_lt_card_sub_one F _ (by omega)

private theorem exponent {n i j : Nat} (hi : i ≤ 3 * n) :
    i + (2 * n + 1) * j = (2 * n + 1) ^ 2 - 1 ↔ i = 2 * n ∧ j = 2 * n := by
  rw [show (2 * n + 1) ^ 2 - 1 = 2 * n + (2 * n + 1) * (2 * n) by
    apply Nat.sub_eq_of_eq_add; ring]
  constructor
  · intro h
    rcases lt_trichotomy j (2 * n) with lt | eq | gt
    · have h' := Nat.mul_le_mul_left (2 * n + 1) (show j + 1 ≤ 2 * n from lt)
      rw [Nat.mul_succ] at h'
      omega
    · subst j; exact ⟨Nat.add_right_cancel h, rfl⟩
    · have h' := Nat.mul_le_mul_left (2 * n + 1) (show 2 * n + 1 ≤ j from gt)
      rw [Nat.mul_succ] at h'
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem norm_sum {n : Nat} (hp : ringChar F = 2 * n + 1)
    (hq : Fintype.card F = (2 * n + 1) ^ 2)
    (g : F[X]) (hg : g.natDegree ≤ 3 * n) :
    (∑ x : F, g.eval x * g.eval x ^ ringChar F) =
    -(g.coeff (2 * n) * g.coeff (2 * n) ^ ringChar F) := by
  have : NeZero (ringChar F) := ⟨by omega⟩
  have : Fact (ringChar F).Prime := CharP.char_is_prime_of_pos F _
  have aux (i j : Nat) (hi : i ∈ range (3 * n + 1)) (hj : j ∈ range (3 * n + 1)) :
      (∑ x : F, g.coeff i * x ^ i * (g.coeff j * x ^ j) ^ ringChar F) =
      if i = 2 * n ∧ j = 2 * n then -(g.coeff i * g.coeff j ^ ringChar F) else 0 := by
    rw [mem_range] at hi hj
    have bound : i + ringChar F * j < 2 * (Fintype.card F - 1) := by
      have h := Fintype.one_lt_card (α := F)
      have pos : n ≠ 0 := by intro e; simp [e] at hq; omega
      rw [hp, hq]
      have e := Nat.mul_le_mul_left (2 * n + 1) (Nat.le_of_lt_succ hj)
      rw [show (2 * n + 1) ^ 2 - 1 = 4 * n ^ 2 + 4 * n by
        apply Nat.sub_eq_of_eq_add; ring]
      nlinarith
    have inner (x : F) : g.coeff i * x ^ i * (g.coeff j * x ^ j) ^ ringChar F =
        g.coeff i * g.coeff j ^ ringChar F * x ^ (i + ringChar F * j) := by
      rw [mul_pow, pow_add, Nat.mul_comm (ringChar F), pow_mul]
      ring
    simp_rw [inner]
    rw [← mul_sum, field_sum bound, hp, hq]
    simp only [exponent (Nat.le_of_lt_succ hi)]
    split <;> simp
  have expansion (x : F) :
      g.eval x ^ ringChar F =
      ∑ i ∈ range (3 * n + 1), (g.coeff i * x ^ i) ^ ringChar F := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg), ← frobenius_def, map_sum]
    simp only [frobenius_def]
  simp_rw [expansion, eval_eq_sum_range' (Nat.lt_succ_of_le hg), sum_mul, mul_sum]
  rw [sum_comm]
  have mem : 2 * n ∈ range (3 * n + 1) := by rw [mem_range]; omega
  apply Eq.trans _ (show (∑ i ∈ range (3 * n + 1), ∑ j ∈ range (3 * n + 1),
      if i = 2 * n ∧ j = 2 * n then -(g.coeff i * g.coeff j ^ ringChar F) else 0) = _
    by simp [ite_and, mem])
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj => aux i j hi hj

/-- Trace modulo p after any translation of the x-coordinate. -/
theorem trace_norm {n : Nat} (E : Curve F) (hp : ringChar F = 2 * n + 1)
    (hq : Fintype.card F = ringChar F ^ 2)
    (f : F[X]) (t : F) (hf : f.natDegree ≤ 3) (eval : ∀ x, f.eval x = E.rhs (x + t)) :
    (E.trace : F) = (f ^ n).coeff (2 * n) * ((f ^ n).coeff (2 * n)) ^ ringChar F := by
  have odd : ringChar F ≠ 2 := by omega
  have deg : (f ^ n).natDegree ≤ 3 * n := by
    rw [natDegree_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_right n hf
  have half : Fintype.card F / 2 = n + n * ringChar F := by
    rw [hq, hp]
    rw [show (2 * n + 1) ^ 2 = 2 * (n + n * (2 * n + 1)) + 1 by ring]
    omega
  have e (x : F) : (quadraticChar F (E.rhs (x + t)) : F) =
      (f ^ n).eval x * (f ^ n).eval x ^ ringChar F := by
    rw [quadraticChar_eq_pow_of_char_ne_two' odd, half, pow_add, pow_mul, eval_pow, eval]
  rw [E.trace_eq odd, Int.cast_neg, Int.cast_sum]
  have eq := Fintype.sum_equiv (Equiv.addRight t)
    (fun x : F => (f ^ n).eval x * (f ^ n).eval x ^ ringChar F)
    (fun y => (quadraticChar F (E.rhs y) : F)) (fun x => (e x).symm)
  rw [← eq, norm_sum hp (by rw [hq, hp]) _ deg, neg_neg]

end CGL
