module

public import Foundation.Isogeny.SIKE.Public.Curve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous doubling and tripling, specification §§1.1.6–1.1.7

The relation allows a zero pair during symbolic rewriting. A final
nonzero coordinate is required separately by every certificate.
-/

@[expose] public section

namespace SIKE.Public

open WeierstrassCurve.Affine

variable {F : Type} [Field F]

/-- Homogeneous abscissa relation, including the point at infinity. -/
def Rep : Points F → F × F → Prop
  | .zero, t => t.2 = 0
  | .some x _ _, t => t.1 = x * t.2

/-- Doubling on E₀ without division. -/
def dbl (t : F × F) : F × F :=
  let x := t.1
  let z := t.2
  ((x ^ 2 - z ^ 2) ^ 2, 4 * x * z * (x ^ 2 + 6 * x * z + z ^ 2))

/-- Tripling on E₀ without division. -/
def tpl (t : F × F) : F × F :=
  let x := t.1
  let z := t.2
  let r := x ^ 4 - 24 * x * z ^ 3 - 6 * x ^ 2 * z ^ 2 - 3 * z ^ 4
  let d := 3 * x ^ 4 + 24 * x ^ 3 * z + 6 * x ^ 2 * z ^ 2 - z ^ 4
  (x * r ^ 2, z * d ^ 2)

/-- Polynomial of the tripling numerator at Z=1. -/
def num (x : F) := x ^ 4 - 24 * x - 6 * x ^ 2 - 3

/-- Polynomial of the tripling denominator at Z=1. -/
def den (x : F) := 3 * x ^ 4 + 24 * x ^ 3 + 6 * x ^ 2 - 1

private def deriv (x : F) := 3 * x ^ 2 + 12 * x + 1

private def tangent (x y : F) := deriv x / (2 * y)

private def twice (x y : F) := tangent x y ^ 2 - 6 - x - x

private theorem tangent_sq {x y : F} (odd : (2 : F) ≠ 0) (hy : y ≠ 0)
    (eq : y ^ 2 = rhs x) :
    (x ^ 2 - 1) ^ 2 = twice x y * (4 * y ^ 2) := by
  rw [twice, tangent, div_pow, mul_pow, deriv]
  field_simp
  rw [rhs] at eq
  linear_combination (32 * x + 96) * eq

private theorem tangent_delta {x y : F} (odd : (2 : F) ≠ 0) (hy : y ≠ 0)
    (eq : y ^ 2 = rhs x) : den x = 4 * y ^ 2 * (x - twice x y) := by
  have h := tangent_sq odd hy eq
  rw [rhs] at eq
  rw [den]
  linear_combination -h - 4 * x * eq

private theorem identity (x : F) :
    x * num x ^ 2 = x * den x ^ 2 + 64 * rhs x ^ 3 - 8 * rhs x * deriv x * den x := by
  rw [num, den, rhs, deriv]
  ring

private theorem secant {x y : F} (odd : (2 : F) ≠ 0) (hy : y ≠ 0)
    (eq : y ^ 2 = rhs x) (ne : x ≠ twice x y) :
    let z := twice x y
    let v := -(tangent x y * (z - x) + y)
    x * num x ^ 2 = (((y - v) / (x - z)) ^ 2 - 6 - x - z) * den x ^ 2 := by
  intro z v
  have hd := tangent_delta odd hy eq
  have nz := sub_ne_zero.mpr ne
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero _ odd
  have hden : den x ≠ 0 := by rw [hd]; exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ hy)) nz
  have slope : (y - v) / (x - z) = 8 * y ^ 3 / den x - tangent x y := by
    rw [hd]
    unfold v z
    field_simp
    ring
  rw [slope, identity, ← eq]
  unfold z twice tangent
  field_simp
  ring

variable {x y : F} [DecidableEq F]

omit [DecidableEq F] in
private theorem hy_ne (odd : (2 : F) ≠ 0) (hy : y ≠ 0) : y ≠ (curve F).negY x y := by
  rw [neg_y]
  intro eq
  exact mul_ne_zero odd hy (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp eq)

private theorem slope (odd : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (curve F).slope x x y y = tangent x y := by
  rw [slope_of_Y_ne rfl (hy_ne odd hy), neg_y]
  simp only [curve, tangent, deriv]
  congr 1 <;> ring

private theorem dbl_x (odd : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (curve F).addX x x ((curve F).slope x x y y) = twice x y := by
  rw [slope odd hy]
  simp [addX, curve, twice]

private theorem dbl_y (odd : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (curve F).addY x x y ((curve F).slope x x y y) =
      -(tangent x y * (twice x y - x) + y) := by
  rw [addY, neg_y, negAddY, dbl_x odd hy, slope odd hy]

omit [DecidableEq F] in
theorem Rep.scale {P : Points F} {X Z : F} (h : Rep P (X, Z)) (u : F) :
    Rep P (X * u, Z * u) := by
  cases P with
  | zero => exact mul_eq_zero_of_left h _
  | some x y hx => change X = x * Z at h; change X * u = x * (Z * u); rw [h, mul_assoc]

private theorem double_affine (odd : (2 : F) ≠ 0) (h : (curve F).Nonsingular x y) :
    Rep (2 • Point.some x y h) ((x ^ 2 - 1) ^ 2, 4 * rhs x) := by
  have eq := (equation _ _).mp h.1
  rw [two_smul]
  by_cases hy : y = 0
  · rw [Point.add_self_of_Y_eq (by rw [neg_y, hy, neg_zero]), ← eq, hy]
    change 4 * (0 : F) ^ 2 = 0
    ring
  · rw [Point.add_self_of_Y_ne (hy_ne odd hy), Rep]
    dsimp only
    rw [dbl_x odd hy, ← eq, tangent_sq odd hy eq]

private theorem triple_affine (odd : (2 : F) ≠ 0) (h : (curve F).Nonsingular x y) :
    Rep (3 • Point.some x y h) (x * num x ^ 2, den x ^ 2) := by
  have eq := (equation _ _).mp h.1
  rw [show 3 = 2 + 1 by rfl, succ_nsmul, two_smul]
  by_cases hy : y = 0
  · rw [Point.add_self_of_Y_eq (by rw [neg_y, hy, neg_zero]), zero_add, Rep]
    dsimp only
    simp [identity, ← eq, hy]
  rw [add_comm, Point.add_self_of_Y_ne (hy_ne odd hy)]
  by_cases ne : x = twice x y
  · have e : (curve F).addX x x ((curve F).slope x x y y) = x := (dbl_x odd hy).trans ne.symm
    have ey : y = (curve F).negY x ((curve F).addY x x y ((curve F).slope x x y y)) := by
      rw [neg_y, dbl_y odd hy, ← ne, sub_self, mul_zero, zero_add, neg_neg]
    rw [Point.add_of_Y_eq e.symm (by rw [e]; exact ey)]
    change den x ^ 2 = 0
    rw [tangent_delta odd hy eq, ← ne, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  · have nx : x ≠ (curve F).addX x x ((curve F).slope x x y y) := by
      rwa [dbl_x odd hy]
    rw [Point.add_of_X_ne nx, Rep]
    dsimp only
    rw [addX, slope_of_X_ne nx, dbl_x odd hy, dbl_y odd hy]
    simp only [curve, zero_mul, add_zero]
    exact secant odd hy eq ne

variable {P : Points F} {t : F × F}

/-- Homogeneous doubling agrees with the affine group, even at two-torsion. -/
theorem Rep.double (odd : (2 : F) ≠ 0) (h : Rep P t) : Rep (2 • P) (dbl t) := by
  rcases t with ⟨X, Z⟩
  cases P with
  | zero =>
    change Z = 0 at h
    rw [h, show (Point.zero : Points F) = 0 from rfl, smul_zero]
    change (dbl (X, 0)).2 = 0
    simp [dbl]
  | some x y he =>
    change X = x * Z at h
    rw [h, show dbl (x * Z, Z) = ((x ^ 2 - 1) ^ 2 * Z ^ 4, 4 * rhs x * Z ^ 4) by
      simp only [dbl, rhs]; congr 1 <;> ring]
    exact (double_affine odd he).scale _

/-- Homogeneous tripling agrees with the affine group, even at three-torsion. -/
theorem Rep.triple (odd : (2 : F) ≠ 0) (h : Rep P t) : Rep (3 • P) (tpl t) := by
  rcases t with ⟨X, Z⟩
  cases P with
  | zero =>
    change Z = 0 at h
    rw [h, show (Point.zero : Points F) = 0 from rfl, smul_zero]
    change (tpl (X, 0)).2 = 0
    simp [tpl]
  | some x y he =>
    change X = x * Z at h
    rw [h, show tpl (x * Z, Z) = (x * num x ^ 2 * Z ^ 9, den x ^ 2 * Z ^ 9) by
      simp only [tpl, num, den]; congr 1 <;> ring]
    exact (triple_affine odd he).scale _

end SIKE.Public
