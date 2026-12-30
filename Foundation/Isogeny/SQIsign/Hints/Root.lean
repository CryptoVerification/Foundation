module

public import Foundation.Isogeny.Quadratic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

/-!
# SQIsign v3.0, Algorithms 4.34 and 4.35

The choice of sign in the extension-field square root matters to
ProjectiveDifference. Multiplication of the input by a fourth power
from the ground field scales the chosen output by its square.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus QuadraticAlgebra

variable {p : Nat} [m : Modulus p]

/-- The norm in Algorithm 4.34. -/
def norm (z : K p) : ZMod p := z.re ^ 2 + z.im ^ 2

theorem norm_eq (z : K p) : norm z = QuadraticAlgebra.norm z := by
  rw [norm, norm_def]
  ring

theorem norm_ne {z : K p} (h : z ≠ 0) : norm z ≠ 0 := by
  intro e
  have d := algebraMap_norm_eq_mul_star z
  rw [← norm_eq, e, map_zero] at d
  exact mul_ne_zero h (star_ne_zero.mpr h) d.symm

/-- Ground field scalar inclusion. -/
def base (a : ZMod p) : K p := algebraMap _ _ a

theorem base_mul (c x y : ZMod p) :
    base c * (⟨x, y⟩ : K p) = ⟨c * x, c * y⟩ := by
  simp [base, algebraMap_eq, mk_mul_mk]

theorem base_ne {a : ZMod p} (h : a ≠ 0) : base a ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap_injective (a := (-1 : ZMod p)) (b := 0))).mpr h

theorem sq (x y : ZMod p) :
    (⟨x, y⟩ : K p) ^ 2 = ⟨x ^ 2 - y ^ 2, 2 * x * y⟩ := by
  rw [pow_two, mk_mul_mk]
  congr 1 <;> ring

theorem two : (2 : ZMod p) ≠ 0 := by
  intro e
  exact odd p (by rw [← map_ofNat (algebraMap (ZMod p) (K p)) 2, e, map_zero])

/-- Modular square root from Algorithm 4.20. -/
def modular (x : ZMod p) : ZMod p := x ^ ((p + 1) / 4)

theorem modular_sq {x : ZMod p} (h : IsSquare x) : modular x ^ 2 = x := by
  obtain ⟨y, rfl⟩ := (isSquare_iff_exists_sq _).mp h
  have hp := m.residue
  rw [modular, ← pow_mul, ← pow_mul, show 2 * ((p + 1) / 4 * 2) = p + 1 by omega,
    pow_succ, ZMod.pow_card, pow_two]

/-- Branch of lines 1–3, including the purely real case. -/
def delta (z : K p) : ZMod p := if z.im = 0 then z.re else modular (norm z)

/-- Lines 4–12 of Algorithm 4.35. -/
def finish (x y d : ZMod p) : K p :=
  let a := x + d
  let t := 2 * a
  let h := t ^ ((p - 3) / 4)
  let u := a * h
  let v := y * h
  if (2 * u) ^ 2 = t then ⟨u, v⟩ else ⟨v, -u⟩

/-- The deterministic extension-field square root. -/
def root (z : K p) : K p := finish z.re z.im (delta z)

private theorem delta_sq {z : K p} (h : IsSquare (norm z)) :
    delta z ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [delta]
  split
  · rename_i e
    rw [e, zero_pow (by decide : 2 ≠ 0), add_zero]
  · exact modular_sq h

private theorem criterion {t : ZMod p} (ht : t ≠ 0) :
    t * (t ^ ((p - 3) / 4)) ^ 2 = 1 ∨ t * (t ^ ((p - 3) / 4)) ^ 2 = -1 := by
  have hp := m.residue
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add,
    show 2 + (p - 3) / 4 * (2 * 2) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ht, one_pow]

private theorem finish_sq {x y d : ZMod p} (hd : d ^ 2 = x ^ 2 + y ^ 2)
    (ht : 2 * (x + d) ≠ 0) : finish x y d ^ 2 = ⟨x, y⟩ := by
  let t := 2 * (x + d)
  let a := t ^ ((p - 3) / 4)
  let u := (x + d) * a
  let v := y * a
  have re : u ^ 2 - v ^ 2 = x * (t * a ^ 2) := by
    unfold u v t
    linear_combination a ^ 2 * hd
  have im : 2 * u * v = y * (t * a ^ 2) := by unfold u v t; ring
  have test : (2 * u) ^ 2 = t * (t * a ^ 2) := by unfold u t; ring
  change (if (2 * u) ^ 2 = t then (⟨u, v⟩ : K p) else ⟨v, -u⟩) ^ 2 = _
  rcases criterion ht with e | e
  · change t * a ^ 2 = 1 at e
    rw [test, e, mul_one, if_pos rfl, sq, re, im, e, mul_one, mul_one]
  · change t * a ^ 2 = -1 at e
    have ne : t * -1 ≠ t := by
      intro eq
      exact mul_ne_zero two ht (by rw [two_mul]; linear_combination -eq)
    rw [test, e, if_neg ne, sq]
    rw [e] at re im
    congr 1
    · linear_combination -re
    · linear_combination -im

theorem root_sq_of_norm {z : K p} (h : IsSquare (norm z)) : root z ^ 2 = z := by
  have hd := delta_sq h
  by_cases ht : 2 * (z.re + delta z) = 0
  · have e := (mul_eq_zero.mp ht).resolve_left two
    have him : z.im = 0 := by
      apply sq_eq_zero_iff.mp
      linear_combination (delta z - z.re) * e - hd
    have he : z.re = 0 := by
      apply (mul_eq_zero.mp (show 2 * z.re = 0 from ?_)).resolve_left two
      rw [two_mul]
      simpa only [delta, if_pos him] using e
    rw [root, finish, delta, he, him]
    simp only [ite_true, add_zero, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    change (0 : K p) ^ 2 = z
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact QuadraticAlgebra.ext he.symm him.symm
  · exact finish_sq hd ht

theorem square_iff (z : K p) : IsSquare z ↔ IsSquare (norm z) := by
  constructor
  · rw [norm_eq]
    exact fun h => h.map _
  · exact fun h => (isSquare_iff_exists_sq _).mpr ⟨root z, (root_sq_of_norm h).symm⟩

theorem root_sq (x : K p) : root (x ^ 2) ^ 2 = x ^ 2 :=
  root_sq_of_norm ((square_iff _).mp (IsSquare.sq _))

private theorem modular_scale (c x : ZMod p) :
    modular (c ^ 8 * x) = c ^ 4 * modular x := by
  have hp := m.residue
  have h : c ^ (p + 1) = c ^ 2 := by rw [pow_succ, ZMod.pow_card, pow_two]
  rw [modular, modular, mul_pow, ← pow_mul, show 8 * ((p + 1) / 4) = (p + 1) * 2 by omega,
    pow_mul, h, ← pow_mul]

private theorem delta_scale {c : ZMod p} (hc : c ≠ 0) (x y : ZMod p) :
    delta (⟨c ^ 4 * x, c ^ 4 * y⟩ : K p) = c ^ 4 * delta (⟨x, y⟩ : K p) := by
  by_cases e : y = 0
  · simp [delta, e]
  have ne := mul_ne_zero (pow_ne_zero 4 hc) e
  have h : (c ^ 4 * x) ^ 2 + (c ^ 4 * y) ^ 2 = c ^ 8 * (x ^ 2 + y ^ 2) := by ring
  simp only [delta, if_neg ne, if_neg e, norm, h, modular_scale]

private theorem finish_scale {c : ZMod p} (hc : c ≠ 0) (x y d : ZMod p) :
    finish (c ^ 4 * x) (c ^ 4 * y) (c ^ 4 * d) = base (c ^ 2) * finish x y d := by
  have hp := m.residue
  let k := (p - 3) / 4
  let t := 2 * (x + d)
  have h : c ^ 4 * (c ^ 4 * t) ^ k = c ^ 2 * t ^ k := by
    rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, show 4 + 4 * k = 2 + (p - 1) by
      unfold k; omega, pow_add, ZMod.pow_card_sub_one_eq_one hc, mul_one]
  have hu (z : ZMod p) : c ^ 4 * z * (c ^ 4 * t) ^ k = c ^ 2 * (z * t ^ k) := by
    linear_combination z * h
  have test (u : ZMod p) : (2 * (c ^ 2 * u)) ^ 2 = c ^ 4 * t ↔ (2 * u) ^ 2 = t := by
    rw [show (2 * (c ^ 2 * u)) ^ 2 = c ^ 4 * (2 * u) ^ 2 by ring,
      mul_right_inj' (pow_ne_zero _ hc)]
  unfold finish
  dsimp only
  rw [← mul_add, show 2 * (c ^ 4 * (x + d)) = c ^ 4 * t by unfold t; ring,
    hu, hu, if_congr (test _) rfl rfl]
  split <;> rw [base_mul]
  rw [mul_neg]

/-- The exact root convention commutes with fourth powers of base-field scalars. -/
theorem root_scale {c : ZMod p} (hc : c ≠ 0) (z : K p) :
    root (base (c ^ 4) * z) = base (c ^ 2) * root z := by
  rcases z with ⟨x, y⟩
  rw [base_mul, root, root, delta_scale hc]
  exact finish_scale hc _ _ _

/-- The normalization used in the sign test of Algorithm 4.94. -/
theorem scaled_sign {c : ZMod p} (hc : c ≠ 0) (z : K p) :
    root ((base (c ^ 2) * z) ^ 2) = base (c ^ 2) * root (z ^ 2) := by
  have h : base (c ^ 2) ^ 2 = base (c ^ 4) := by rw [base, base, ← map_pow, ← pow_mul]
  rw [mul_pow, h, root_scale hc]

theorem two_square (hp : p % 8 = 7) : IsSquare (2 : ZMod p) :=
  (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hp)

end SQIsign.Hints
