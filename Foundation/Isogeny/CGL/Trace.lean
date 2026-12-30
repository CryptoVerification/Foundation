module

public import Foundation.Isogeny.CGL.Roots
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Point counts through a two-isogeny

A double count of the fibres of X = x + a + b/x proves equality of the
Frobenius traces. It applies over every finite field of odd characteristic.
-/

@[expose] public section

namespace CGL.Curve

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : Curve F)

/-- Number of affine rational points on the curve. -/
def count : Nat :=
  (Finset.univ.filter fun z : F × F => z.2 ^ 2 = E.rhs z.1).card

/-- Frobenius trace, including the point at infinity. -/
def trace : ℤ := (Fintype.card F : ℤ) + 1 - (E.count + 1 : ℤ)

theorem trace_eq (odd : ringChar F ≠ 2) :
    E.trace = -∑ x : F, quadraticChar F (E.rhs x) := by
  have c : (E.count : ℤ) = (∑ x : F, quadraticChar F (E.rhs x)) + Fintype.card F := by
    rw [count, ← Finset.sum_boole, Fintype.sum_prod_type]
    have aux (x : F) :
        (∑ y : F, if y ^ 2 = E.rhs x then (1 : ℤ) else 0) =
        quadraticChar F (E.rhs x) + 1 := by
      rw [Finset.sum_boole, ← quadraticChar_card_sqrts odd, Set.toFinset_ofPred]
    simp [aux, Finset.sum_add_distrib]
  rw [trace, c]
  ring

theorem mark_trace (odd : ringChar F ≠ 2) {r s : F} (h : E.Roots r s) :
    (E.mark r).trace = E.trace := by
  rw [trace_eq _ odd, trace_eq _ odd]
  exact congrArg Neg.neg (Fintype.sum_equiv (Equiv.addRight r) _ _ fun x =>
    congrArg (quadraticChar F) (h.translate x))

private theorem horizontal (hb : E.b ≠ 0) (x : F) :
    (∑ z : F, if x ^ 2 + (E.a - z) * x + E.b = 0 then quadraticChar F z else 0) =
    quadraticChar F (E.rhs x) := by
  by_cases hx : x = 0
  · simp [hx, hb, rhs]
  have e (z : F) : x ^ 2 + (E.a - z) * x + E.b = 0 ↔ z = (x ^ 2 + E.a * x + E.b) / x := by
    rw [eq_div_iff hx]
    constructor <;> intro h <;> linear_combination -h
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← one_mul (quadraticChar F _), ← quadraticChar_sq_one' hx, ← map_mul]
  congr 1
  rw [rhs]
  field_simp

private theorem vertical (odd : ringChar F ≠ 2) (z : F) :
    (∑ x : F, if x ^ 2 + (E.a - z) * x + E.b = 0 then quadraticChar F z else 0) =
    quadraticChar F (E.quotient.rhs z) + quadraticChar F z := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero odd
  let D := (E.a - z) ^ 2 - 4 * E.b
  let f : F ≃ F := {
    toFun := fun x => 2 * x + (E.a - z)
    invFun := fun y => (y - (E.a - z)) / 2
    left_inv := by intro x; field_simp; ring
    right_inv := by intro y; field_simp; ring }
  have e (x : F) : x ^ 2 + (E.a - z) * x + E.b = 0 ↔ (f x) ^ 2 = D := by
    change _ ↔ (2 * x + (E.a - z)) ^ 2 = (E.a - z) ^ 2 - 4 * E.b
    rw [← mul_right_inj' (pow_ne_zero 2 h2), mul_zero]
    constructor <;> intro h <;> linear_combination h
  calc
    _ = ∑ y : F, if y ^ 2 = D then quadraticChar F z else 0 :=
      Fintype.sum_equiv f _ _ fun x => by simp only [e]
    _ = (quadraticChar F D + 1) * quadraticChar F z := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← quadraticChar_card_sqrts odd, Set.toFinset_ofPred]
    _ = _ := by
      rw [add_mul, one_mul, ← map_mul]
      have ez : D * z = E.quotient.rhs z := by
        simp only [D, quotient, rhs, disc]
        ring
      rw [ez]

theorem quotient_trace (odd : ringChar F ≠ 2) (hb : E.b ≠ 0) :
    E.quotient.trace = E.trace := by
  rw [trace_eq _ odd, trace_eq _ odd]
  simp_rw [← E.horizontal hb]
  rw [Finset.sum_comm]
  simp_rw [E.vertical odd]
  rw [Finset.sum_add_distrib, quadraticChar_sum_zero odd, add_zero]

end CGL.Curve
