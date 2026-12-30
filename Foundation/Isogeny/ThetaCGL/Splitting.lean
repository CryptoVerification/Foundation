module

public import Foundation.Isogeny.ThetaCGL.FourthRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Radicals from splitting of the public two-isogeny graph

Suppose every quotient of a split valid equation still has split
two-torsion. Two successive quotients give a fourth root of 1 − λ.
Applied after the initial theta transition, this supplies all radicals
needed by both one-dimensional algorithms.
-/

@[expose] public section

namespace ThetaCGL

open CGL (Curve Valid)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Only quotients of equations with all three rational roots are needed. -/
def Splitting (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ {E : Curve F} {r s : F}, Valid E → E.Roots r s →
    ∃ w, w ^ 2 + (move E r).a * w + (move E r).b = 0

namespace Splitting

theorem of_global (odd : ringChar F ≠ 2)
    (split : ∀ E : Curve F, Valid E → ∃ r, r ^ 2 + E.a * r + E.b = 0) :
    Splitting F :=
  fun v k => split _ (valid_move odd v k.value)

theorem of_cgl {root : Curve F → F} (P : CGL.Parameters root) : Splitting F :=
  of_global P.odd fun E v => ⟨root E, P.torsion E v⟩

variable (split : Splitting F) (odd : ringChar F ≠ 2)
include split odd

/-- A split target gives a square root of the marked linear coefficient. -/
theorem marked {E : Curve F} {r s : F} (v : Valid E) (k : E.Roots r s) :
    ∃ y : F, y ^ 2 = r * (r - s) := by
  obtain ⟨w, hw⟩ := split v k
  obtain ⟨sum, prod⟩ := CGL.Curve.roots (E := move E r) hw
  let z := -(move E r).a - w
  have h : (w - z) ^ 2 = 2 ^ 4 * (r * (r - s)) := by
    rw [← k.mark_b, ← Curve.quotient_disc, ← move, Curve.disc]
    change (move E r).a = -(w + z) at sum
    change (move E r).b = w * z at prod
    rw [sum, prod]
    ring
  have := Ring.two_ne_zero odd
  refine ⟨(w - z) / 2 ^ 2, ?_⟩
  rw [div_pow, h, ← pow_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ this)]

/-- First quotient, with the scale divided out. -/
theorem square {s u : F} (hs : s ≠ 0) (v : Valid (legendre s u)) :
    ∃ y : F, y ^ 2 = 1 - u := by
  obtain ⟨y, hy⟩ := split.marked odd v (legendre_roots _ _)
  refine ⟨y / s, ?_⟩
  rw [div_pow, hy, div_eq_iff (pow_ne_zero _ hs)]
  ring

/-- Either choice of the first square root admits another square root. -/
theorem again {s u r : F} (hs : s ≠ 0) (v : Valid (legendre s u))
    (hr : r ^ 2 = 1 - u) : ∃ y : F, y ^ 2 = r := by
  let E := move (legendre s u) s
  have valid : Valid E := valid_move odd v (legendre_roots _ _).value
  have hu : u = 1 - r ^ 2 := by rw [hr]; ring
  have roots : E.Roots (s * (1 + r) ^ 2) (s * (1 - r) ^ 2) := by
    unfold E
    rw [move_formula, hu]
    constructor <;> dsimp only <;> ring
  obtain ⟨y, hy⟩ := split.marked odd valid roots
  have h := right_ne_zero_of_mul (roots.first valid.1)
  have hr' : 1 + r ≠ 0 := fun e => h (by rw [e, zero_pow (by decide : 2 ≠ 0)])
  have h2 := Ring.two_ne_zero odd
  refine ⟨y / (2 * s * (1 + r)), ?_⟩
  rw [div_pow, hy, div_eq_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero h2 hs) hr'))]
  ring

theorem fourth {s u : F} (hs : s ≠ 0) (v : Valid (legendre s u)) :
    ∃ y : F, y ^ 4 = 1 - u := by
  obtain ⟨r, hr⟩ := split.square odd hs v
  obtain ⟨y, hy⟩ := split.again odd hs v hr
  exact ⟨y, by rw [show 4 = 2 * 2 by rfl, pow_mul, hy, hr]⟩

theorem radical {t : Point F} {s : F} (ok : State t s) :
    ∃ y : F, y ^ 4 = radicand t := by
  have v := valid_move odd ok.2.2 (legendre_roots _ _).value
  rw [ok.1.quotient] at v
  obtain ⟨y, hy⟩ := split.fourth odd
    (mul_ne_zero ok.2.1 (ok.1.scale (Ring.two_ne_zero odd))) v
  refine ⟨t.1 * y, ?_⟩
  rw [mul_pow, hy, normalize, radicand, plus, minus]
  have := ok.1.1
  field_simp
  ring

end Splitting

/-- A total root function with a specified public enumeration. -/
def select (order : List F) (d : Nat) (x : F) : F :=
  (order.find? fun y => decide (y ^ d = x)).getD 0

omit [Fintype F] in
theorem select_root (order : List F) (full : ∀ x, x ∈ order) {d : Nat} {x : F}
    (h : ∃ y, y ^ d = x) : select order d x ^ d = x := by
  unfold select
  cases he : order.find? (fun y => decide (y ^ d = x)) with
  | none =>
    obtain ⟨y, hy⟩ := h
    exact False.elim ((List.find?_eq_none.mp he y (full y)) (decide_eq_true hy))
  | some y =>
    have ht := List.find?_some he
    exact of_decide_eq_true ht

omit [DecidableEq F] in
private theorem minus_one (hq : Fintype.card F = ringChar F ^ 2) :
    ∃ i : F, i ^ 2 = -1 := by
  have he : Fintype.card F % 4 ≠ 3 := by
    rw [hq, Nat.pow_mod]
    have h : ringChar F % 4 = 0 ∨ ringChar F % 4 = 1 ∨
        ringChar F % 4 = 2 ∨ ringChar F % 4 = 3 := by omega
    rcases h with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨i, hi⟩ := FiniteField.isSquare_neg_one_iff.mpr he
  exact ⟨i, (pow_two i).trans hi.symm⟩

/-- Supply the square-root convention directly from the splitting condition. -/
theorem of_splitting (odd : ringChar F ≠ 2) (hq : Fintype.card F = ringChar F ^ 2)
    (order : List F) (full : ∀ x, x ∈ order) (split : Splitting F) :
    Parameters (select order 2) := by
  refine ⟨odd, hq, ?_⟩
  intro t s ok
  obtain ⟨y, hy⟩ := split.radical odd ok
  exact select_root order full ⟨y ^ 2, by rw [← pow_mul]; exact hy⟩

/-- Supply the fourth root and the primitive fourth root of unity from
the very same graph assumption and field enumeration. -/
theorem Quartic.of_splitting (odd : ringChar F ≠ 2) (hq : Fintype.card F = ringChar F ^ 2)
    (order : List F) (full : ∀ x, x ∈ order) (split : Splitting F) :
    Quartic.Parameters (select order 4) (select order 2 (-1)) :=
  ⟨odd, hq, select_root order full (minus_one hq),
    fun ok => select_root order full (split.radical odd ok)⟩

end ThetaCGL
