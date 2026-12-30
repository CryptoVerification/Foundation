module

public import Foundation.Isogeny.SIDH.Square
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recover a Montgomery coefficient from three abscissas

SIKE specification §1.2.1. A line through P and −Q has the third
abscissa x(P−Q). Comparing coefficients gives the reconstruction formula.
-/

@[expose] public section

namespace SIDH

variable {F : Type} [Field F]

/-- The three x-coordinates in an uncompressed public key. -/
abbrev Triple (F : Type) := F × F × F

/-- Reject a zero coordinate before evaluation of the rational formula. -/
noncomputable def cfpk (t : Triple F) : Option F := by
  classical
  let x := t.1
  let y := t.2.1
  let z := t.2.2
  exact if x * y * z = 0 then none else
    some ((1 - x*y - x*z - y*z)^2 / (4*x*y*z) - x - y - z)

theorem reject (t : Triple F) :
    cfpk t = none ↔ t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 := by
  classical
  simp only [cfpk]
  split <;> simp_all [mul_eq_zero, or_assoc]

/-- Chord through points of distinct abscissas, written without division. -/
def Chord (a x y z : F) : Prop :=
  ∃ k v : F, x^3 + a*x^2 + x = (k*x+v)^2 ∧ y^3 + a*y^2 + y = (k*y+v)^2 ∧
    z = k^2 - a - x - y

theorem recover {a x y z : F} (odd : (2 : F) ≠ 0) (ne : x ≠ y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : Chord a x y z) :
    cfpk (x, y, z) = some a := by
  classical
  obtain ⟨k, v, ex, ey, rfl⟩ := h
  let z := k^2 - a - x - y
  have h₁ : 1 - x*y - x*z - y*z = 2*k*v := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-y) * (1 - x*y - x*z - y*z - 2*k*v) = 0 by
      unfold z
      linear_combination ex - ey)).resolve_left (sub_ne_zero.mpr ne)
  have h₂ : x*y*z = v^2 := by
    unfold z at *
    linear_combination ex - x * h₁
  have den : 4*x*y*z ≠ 0 := by
    have four : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero odd odd
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero four hx) hy) hz
  change cfpk (x, y, z) = _
  have hn : x*y*z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  simp only [cfpk, if_neg hn, Option.some.injEq]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add, div_eq_iff den, h₁]
  have h₃ : a + z + y + x = k^2 := by unfold z; ring
  rw [h₃]
  linear_combination -4 * k^2 * h₂

/-- A triple disambiguates the two signs up to simultaneous negation. -/
theorem simultaneous {V : Type} [AddCommGroup V] {p q u v : V}
    (a : u = p ∨ u = -p) (b : v = q ∨ v = -q)
    (c : u - v = p - q ∨ u - v = -(p - q)) :
    (u = p ∧ v = q) ∨ (u = -p ∧ v = -q) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases c with e | e
    · exact Or.inl ⟨rfl, sub_right_inj.mp e⟩
    · rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add] at e
      exact Or.inr ⟨sub_right_inj.mp e.symm, rfl⟩
  · rcases c with e | e
    · exact Or.inl ⟨sub_left_inj.mp e, rfl⟩
    · rw [neg_sub, sub_eq_add_neg, add_comm, ← sub_eq_add_neg] at e
      exact Or.inr ⟨rfl, sub_left_inj.mp e.symm⟩
  · exact Or.inr ⟨rfl, rfl⟩

end SIDH
