module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Pointed elliptic curves and the CGL two-isogeny step

A marked root at zero specifies a kernel of order two. We retain the kernel
when labelling an oriented edge, even when two edges have equal endpoints.
-/

@[expose] public section

namespace CGL

variable {F : Type} [Field F]

/-- Coefficients of y² = x(x² + ax + b), marked at (0, 0). -/
structure Curve (F : Type) where
  /-- Quadratic coefficient. -/
  a : F
  /-- Linear coefficient. -/
  b : F

/-- The vertex of the dart u = a²/b, given by its j-invariant. -/
def vertex (u : F) : F := 256 * (u - 3) ^ 3 / (u - 4)

/-- The reversed dart, with the image of the other two roots marked. -/
def dual (u : F) : F := 4 * u / (u - 4)

namespace Curve

variable (E : Curve F)

/-- Weierstrass model of a pointed curve. -/
def model : WeierstrassCurve F := ⟨0, E.a, 0, E.b, 0⟩

/-- Right hand side of the curve equation. -/
def rhs (x : F) : F := x * (x ^ 2 + E.a * x + E.b)

/-- The discriminant of the remaining quadratic factor. -/
def disc : F := E.a ^ 2 - 4 * E.b

/-- The three roots are simple. -/
def Regular : Prop := E.b ≠ 0 ∧ E.disc ≠ 0

/-- A dart is invariant under scaling of the coordinates. -/
def dart : F := E.a ^ 2 / E.b

/-- Output field element. -/
def digest : F := vertex E.dart

/-- Quotient by the marked two-torsion, with its dual kernel marked at zero. -/
def quotient : Curve F := ⟨-2 * E.a, E.disc⟩

/-- Affine quotient map off the kernel. -/
def image (x y : F) : F × F :=
  (x + E.a + E.b / x, y * (1 - E.b / x ^ 2))

theorem discriminant : E.model.Δ = 2 ^ 4 * E.b ^ 2 * E.disc := by
  simp only [model, disc, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem elliptic (odd : (2 : F) ≠ 0) (h : E.Regular) : E.model.IsElliptic := by
  constructor
  rw [E.discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ odd) (pow_ne_zero _ h.1)) h.2

theorem dart_ne (h : E.Regular) : E.dart ≠ 4 := by
  intro he
  exact h.2 (sub_eq_zero.mpr ((div_eq_iff h.1).mp he))

theorem j_eq [E.model.IsElliptic] (h : E.Regular) :
    E.model.j = E.digest := by
  have c : E.model.c₄ = 2 ^ 4 * (E.a ^ 2 - 3 * E.b) := by
    simp only [model, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hb := h.1
  have hd := h.2
  have hu := sub_ne_zero.mpr (E.dart_ne h)
  rw [WeierstrassCurve.j, c, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    E.discriminant, digest, vertex]
  field_simp
  simp only [dart, disc]
  field_simp
  ring

/-- Scaling the x-coordinate by k leaves the marked class unchanged. -/
theorem scale (k : F) (hk : k ≠ 0) :
    (Curve.mk (k * E.a) (k ^ 2 * E.b)).dart = E.dart := by
  simp only [dart, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hk)

theorem quotient_disc : E.quotient.disc = 2 ^ 4 * E.b := by
  simp only [quotient, disc]
  ring

theorem quotient_regular (odd : (2 : F) ≠ 0) (h : E.Regular) : E.quotient.Regular :=
  ⟨h.2, by rw [quotient_disc]; exact mul_ne_zero (pow_ne_zero _ odd) h.1⟩

theorem quotient_dart (h : E.Regular) : E.quotient.dart = dual E.dart := by
  have hb := h.1
  have hd := h.2
  have hu := sub_ne_zero.mpr (E.dart_ne h)
  rw [dual]
  simp only [quotient, dart, disc] at *
  field_simp
  ring

theorem double_quotient (odd : (2 : F) ≠ 0) : E.quotient.quotient.dart = E.dart := by
  have h : E.quotient.quotient = ⟨2 ^ 2 * E.a, (2 ^ 2) ^ 2 * E.b⟩ := by
    rw [show E.quotient.quotient = ⟨-2 * E.quotient.a, E.quotient.disc⟩ from rfl,
      quotient_disc]
    simp only [quotient]
    congr 1 <;> ring
  rw [h, scale _ _ (pow_ne_zero _ odd)]

theorem image_on_curve {x y : F} (hx : x ≠ 0) (h : y ^ 2 = E.rhs x) :
    (E.image x y).2 ^ 2 = E.quotient.rhs (E.image x y).1 := by
  simp only [image, mul_pow, h, rhs, quotient, disc]
  field_simp
  ring

/-- Both unmarked two-torsion points map to the dual kernel. -/
theorem image_root (r : F) (hr : r ≠ 0) (h : r ^ 2 + E.a * r + E.b = 0) :
    E.image r 0 = (0, 0) := by
  simp only [image, zero_mul, Prod.mk.injEq, and_true]
  field_simp
  linear_combination h

end Curve
end CGL
