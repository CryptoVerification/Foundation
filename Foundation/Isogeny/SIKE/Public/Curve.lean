module

public import Foundation.Isogeny.SIKE
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Foundation.Isogeny.Quadratic
import Mathlib.Tactic.LinearCombination

/-!
# Historical SIKE starting curve

The computations in this directory concern the public constants in
sections 1.3 and 1.6 of the withdrawn specification. The extension is
a field with i² = −1. The group law is mathlib's affine point group.
-/

@[expose] public section

namespace SIKE.Public

open WeierstrassCurve WeierstrassCurve.Affine

variable (F : Type) [Field F]

/-- E₀ from §1.3.2, in mathlib's Weierstrass form. -/
def curve : Affine F := ⟨0, 6, 0, 1, 0⟩

/-- The group on the nonsingular affine points and the point at infinity. -/
abbrev Points := (curve F).Point

variable {F}

/-- The cubic of the public curve. -/
def rhs (x : F) := x ^ 3 + 6 * x ^ 2 + x

theorem equation (x y : F) : (curve F).Equation x y ↔ y ^ 2 = rhs x := by
  simp [equation_iff, curve, rhs]

theorem discriminant : (curve F).Δ = 2 ^ 9 := by
  simp only [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem elliptic (odd : (2 : F) ≠ 0) : (curve F).IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  exact pow_ne_zero _ odd

theorem invariant [(curve F).IsElliptic] : (curve F).j = 287496 := by
  have d := (curve F).isUnit_Δ.ne_zero
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ',
    ← div_eq_inv_mul, div_eq_iff d, discriminant]
  simp only [curve, c₄, b₂, b₄]
  ring

theorem nonsingular (odd : (2 : F) ≠ 0) {x y : F} (h : y ^ 2 = rhs x) :
    (curve F).Nonsingular x y := by
  have := elliptic odd
  exact equation_iff_nonsingular.mp ((equation x y).mpr h)

/-- Infinity has no x-coordinate. -/
def xCoord : Points F → Option F
  | .zero => none
  | .some x _ _ => some x

theorem neg_y (x y : F) : (curve F).negY x y = -y := by
  simp [curve, negY]

variable {x y z u v : F}

/-- The public x-coordinate r = x(P−Q) is checked without division. -/
def Difference (x u y v z : F) : Prop :=
  (u + v) ^ 2 = (z + 6 + x + y) * (x - y) ^ 2

theorem Difference.slope (h : Difference x u y v z) (ne : x ≠ y) :
    z = ((u + v) / (x - y)) ^ 2 - 6 - x - y := by
  rw [div_pow, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq,
    eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr ne))]
  rw [h]
  ring

theorem Difference.point [DecidableEq F] (h : Difference x u y v z) (ne : x ≠ y)
    (P : (curve F).Nonsingular x u) (Q : (curve F).Nonsingular y v) :
    xCoord (Point.some x u P - Point.some y v Q) = some z := by
  classical
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne ne, xCoord, slope_of_X_ne ne, neg_y]
  simp only [addX, curve, zero_mul, add_zero, sub_neg_eq_add, h.slope ne]

theorem Difference.restore (h : Difference x u y v z) (odd : (2 : F) ≠ 0)
    (ne : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (P : u ^ 2 = rhs x) (Q : v ^ 2 = rhs y) : SIDH.cfpk (x, y, z) = some 6 := by
  let k := (u + v) / (x - y)
  have he : k * (x - y) = u + v := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  apply SIDH.recover odd ne hx hy hz
  refine ⟨k, u - k * x, ?_, ?_, h.slope ne⟩
  · rw [add_sub_cancel, P]
    rfl
  · rw [show k * y + (u - k * x) = -v by linear_combination -he, neg_sq, Q]
    rfl

end SIKE.Public
