module

public import Foundation.Isogeny.CGL.Walk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exceptional inputs to the affine two-isogeny formulas

The total evaluation includes the point at infinity and the marked point.
Division occurs only off the kernel. The hash itself uses only coefficients.
-/

@[expose] public section

namespace CGL.Curve

variable {F : Type} [Field F] (E : Curve F)

/-- None denotes the point at infinity. -/
def OnCurve : Option (F × F) → Prop
  | none => True
  | some (x, y) => y ^ 2 = E.rhs x

section

variable [DecidableEq F]

/-- Total point evaluation, sending the marked kernel to infinity. -/
def push : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) => if x = 0 then none else some (E.image x y)

theorem push_valid {P : Option (F × F)} (h : E.OnCurve P) :
    E.quotient.OnCurve (E.push P) := by
  rcases P with _ | ⟨x, y⟩
  · trivial
  · rw [push]
    split
    · trivial
    next hx => exact E.image_on_curve hx h

theorem kernel {P : Option (F × F)} (h : E.OnCurve P) :
    E.push P = none ↔ P = none ∨ P = some (0, 0) := by
  rcases P with _ | ⟨x, y⟩
  · simp [push]
  · by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by simpa [OnCurve, rhs] using h
      simp [push, hy]
    · simp [push, hx]

theorem push_root {r s : F} (reg : E.Regular) (h : E.Roots r s) :
    E.push (some (r, 0)) = some (0, 0) := by
  rw [push, if_neg (h.first reg), E.image_root _ (h.first reg) h.value]

end

theorem image_nonzero {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : y ^ 2 = E.rhs x) :
    (E.image x y).1 ≠ 0 := by
  have e : (E.image x y).1 = y ^ 2 / x ^ 2 := by
    rw [image, h, rhs]
    dsimp only
    field_simp
  rw [e]
  exact div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hx)

/-- Off the two-torsion, the x-coordinate of two successive quotients
agrees with the tangent formula after rescaling by four. -/
theorem double_x (odd : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = E.rhs x) :
    (E.quotient.image (E.image x y).1 (E.image x y).2).1 =
      4 * (((3 * x ^ 2 + 2 * E.a * x + E.b) / (2 * y)) ^ 2 - E.a - 2 * x) := by
  let X := (E.image x y).1
  have hX : X ≠ 0 := E.image_nonzero hx hy h
  have he : X * x = x ^ 2 + E.a * x + E.b := by
    simp only [X, image]
    field_simp
  have he' : y ^ 2 = X * x ^ 2 := by rw [h, rhs, ← he]; ring
  change X + -2 * E.a + (E.a ^ 2 - 4 * E.b) / X = _
  rw [div_pow, mul_pow (2 : F), he']
  field_simp
  linear_combination 4 * (X * x + 3 * E.a * x + 9 * x ^ 2 + E.b) * he

/-- The matching y-coordinate identity after rescaling by eight. -/
theorem double_y (odd : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = E.rhs x) :
    let m := (3 * x ^ 2 + 2 * E.a * x + E.b) / (2 * y)
    (E.quotient.image (E.image x y).1 (E.image x y).2).2 =
      8 * (m * (x - (m ^ 2 - E.a - 2 * x)) - y) := by
  intro m
  let X := (E.image x y).1
  have hX : X ≠ 0 := E.image_nonzero hx hy h
  have he : X * x = x ^ 2 + E.a * x + E.b := by
    simp only [X, image]
    field_simp
  have he' : y ^ 2 = X * x ^ 2 := by rw [h, rhs, ← he]; ring
  have hd : X + -2 * E.a + E.disc / X = 4 * (m ^ 2 - E.a - 2 * x) :=
    E.double_x odd hx hy h
  change y * (1 - E.b / x ^ 2) * (1 - E.disc / X ^ 2) = _
  apply mul_left_cancel₀ hy
  rw [← mul_assoc, ← mul_assoc, ← pow_two, he']
  have rhs_eq : y * (8 * (m * (x - (m ^ 2 - E.a - 2 * x)) - y)) =
      (3 * x ^ 2 + 2 * E.a * x + E.b) * (4 * x - (X + -2 * E.a + E.disc / X)) -
      8 * (X * x ^ 2) := by
    rw [hd, ← he']
    unfold m
    field_simp
    ring
  rw [rhs_eq, disc]
  field_simp
  linear_combination ((12 * x + 2 * E.a) * X - 2 * (E.a ^ 2 - 4 * E.b)) * he

end CGL.Curve

namespace CGL.Parameters

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {root : Curve F → F}

/-- Both denominators used to compute the final j-invariant are nonzero. -/
theorem denominators (P : Parameters root) {E : Curve F} (valid : Valid E)
    (m : List Bool) : (run root E m).b ≠ 0 ∧ (run root E m).dart - 4 ≠ 0 := by
  have reg := (P.run_valid valid m).1
  exact ⟨reg.1, sub_ne_zero.mpr (Curve.dart_ne _ reg)⟩

end CGL.Parameters
