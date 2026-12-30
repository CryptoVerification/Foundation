module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Fintype.Prod

/-!
# Montgomery curves over the quadratic field

The arithmetic boundary uses the trace criterion for supersingularity. It
does not require enumerating the points during signature verification.
-/

@[expose] public section

namespace SQIsign

open scoped Classical
noncomputable section

variable {F : Type} [Field F]

/-- The curve y² = x³ + A x² + x. -/
def montgomery (A : F) : WeierstrassCurve F := ⟨0, A, 0, 1, 0⟩

theorem discriminant (A : F) : (montgomery A).Δ = 2 ^ 4 * (A ^ 2 - 4) := by
  simp only [montgomery, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The point at infinity is excluded from this count. -/
def affineCount [Fintype F] (A : F) : Nat :=
  (Finset.univ.filter fun z : F × F =>
    z.2 ^ 2 = z.1 ^ 3 + A * z.1 ^ 2 + z.1).card

/-- A curve identifier uniquely encodes a nonsingular Montgomery coefficient.
The characteristic divides the Frobenius trace exactly when it divides the
affine count over the quadratic field. -/
structure Coordinates (Curve : Type) (p : Nat) where
  /-- Quadratic field. -/
  K : Type
  /-- Field operations. -/
  [field : Field K]
  /-- Finite carrier. -/
  [finite : Fintype K]
  /-- Base characteristic. -/
  [characteristic : CharP K p]
  /-- Extension degree two. -/
  order : Fintype.card K = p ^ 2
  /-- Montgomery coordinates require odd characteristic. -/
  odd : (2 : K) ≠ 0
  /-- Public identifier to coefficient. -/
  coefficient : Curve ↪ K
  /-- No singular curves. -/
  regular : ∀ a, coefficient a ^ 2 ≠ 4
  /-- Supersingularity via the trace criterion. -/
  supersingular : ∀ a, p ∣ affineCount (coefficient a)

attribute [instance] Coordinates.field Coordinates.finite

variable {Curve : Type} {p : Nat} (C : Coordinates Curve p)

/-- Every curve in the backend has a nonsingular mathlib model. -/
theorem Coordinates.elliptic (a : Curve) :
    (montgomery (C.coefficient a)).IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ C.odd) (sub_ne_zero.mpr (C.regular a))

/-- Frobenius trace with the point at infinity included in the group order. -/
theorem Coordinates.trace (a : Curve) :
    (p : ℤ) ∣ (Fintype.card C.K : ℤ) + 1 - (affineCount (C.coefficient a) + 1 : ℤ) := by
  rw [C.order, add_sub_add_right_eq_sub]
  exact dvd_sub (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))
    (by exact_mod_cast C.supersingular a)

end
end SQIsign
