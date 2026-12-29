module

public import Foundation.Isogeny.SQIsign.Hints.Difference
public import Foundation.Isogeny.CGL.Curve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Normalized Montgomery curves in mathlib's point group
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus WeierstrassCurve WeierstrassCurve.Affine

variable {p : Nat} [Modulus p]

/-- Normalized Montgomery equation. -/
def curve (A : K p) : Affine (K p) := ⟨0, A, 0, 1, 0⟩

/-- The group of nonsingular rational points. -/
abbrev Points (A : K p) := (curve A).Point

/-- Cubic of the normalized model. -/
def rhs (A x : K p) := x * (x ^ 2 + A * x + 1)

variable {A x y u v r : K p}

theorem equation : (curve A).Equation x y ↔ y ^ 2 = rhs A x := by
  rw [equation_iff, rhs]
  simp only [curve, zero_mul, one_mul, add_zero]
  rw [show x ^ 3 + A * x ^ 2 + x = x * (x ^ 2 + A * x + 1) by ring]

theorem elliptic (reg : A ^ 2 ≠ 4) : (curve A).IsElliptic := by
  let E : CGL.Curve (K p) := ⟨A, 1⟩
  exact E.elliptic (odd p) ⟨one_ne_zero, by simpa [E, CGL.Curve.disc] using sub_ne_zero.mpr reg⟩

theorem nonsingular (reg : A ^ 2 ≠ 4) (h : y ^ 2 = rhs A x) :
    (curve A).Nonsingular x y := by
  have := elliptic reg
  exact equation_iff_nonsingular.mp (equation.mpr h)

/-- The distinguished order-two point of the Montgomery model. -/
def marked (reg : A ^ 2 ≠ 4) : Points A :=
  .some 0 0 (nonsingular reg (by simp [rhs]))

/-- Affine coordinate on finite points. Results involving this function
require finiteness or separately account for infinity. -/
def X : Points A → K p
  | .zero => 0
  | .some x _ _ => x

theorem negY (A x y : K p) : (curve A).negY x y = -y := by
  simp [curve, WeierstrassCurve.Affine.negY]

@[simp]
theorem X_neg (P : Points A) : X (-P) = X P := by
  cases P <;> rfl

theorem x_equal {P Q : Points A} (hp : P ≠ 0) (hq : Q ≠ 0) :
    X P = X Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => contradiction
  | some =>
    cases Q with
    | zero => contradiction
    | some => exact Point.X_eq_iff

theorem x_zero {P : Points A} (reg : A ^ 2 ≠ 4) (hp : P ≠ 0) (h : X P = 0) :
    P = marked reg := by
  cases P with
  | zero => contradiction
  | some x y h' =>
    change x = 0 at h
    subst x
    have hy := equation.mp h'.1
    simp only [rhs, zero_mul, sq_eq_zero_iff] at hy
    subst y
    rfl

theorem two_y (h : (curve A).Nonsingular x y) :
    (2 : Nat) • Point.some _ _ h = 0 ↔ y = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, negY]
  simp only [true_and]
  rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right (odd p)]

theorem marked_order (reg : A ^ 2 ≠ 4) : (2 : Nat) • marked reg = 0 :=
  (two_y _).mpr rfl

private theorem tangent (h : (curve A).Nonsingular x y) (hy : y ≠ 0) :
    X ((2 : Nat) • Point.some _ _ h) =
      ((3 * x ^ 2 + 2 * A * x + 1) / (2 * y)) ^ 2 - A - x - x := by
  have hn : y ≠ (curve A).negY x y := by
    rw [negY]
    intro eq
    exact mul_ne_zero (odd p) hy (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp eq)
  rw [two_smul, Point.add_self_of_Y_ne hn, X, addX, slope_of_Y_ne rfl hn, negY]
  simp only [curve, zero_mul, add_zero]
  congr 4
  ring

theorem double_eq (h : (curve A).Nonsingular x y) (hy : y ≠ 0) :
    X ((2 : Nat) • Point.some _ _ h) = (x ^ 2 - 1) ^ 2 / (4 * rhs A x) := by
  have eq := equation.mp h.1
  have := odd p
  rw [tangent h hy, ← eq, show (4 : K p) = 2 ^ 2 by ring]
  field_simp
  rw [rhs] at eq
  linear_combination -(4 * A + 8 * x) * eq

theorem double_square {P : Points A} (fin : (2 : Nat) • P ≠ 0) (hr : rhs A r = 0) :
    IsSquare (X ((2 : Nat) • P) - r) := by
  cases P with
  | zero => exact False.elim (fin (by rw [two_smul]; exact zero_add _))
  | some x y h =>
    have hy : y ≠ 0 := mt (two_y h).mpr fin
    have := odd p
    have eq := equation.mp h.1
    rw [double_eq h hy, ← eq, show (4 : K p) = 2 ^ 2 by ring, isSquare_iff_exists_sq]
    refine ⟨((x - r) ^ 2 - (3 * r ^ 2 + 2 * A * r + 1)) / (2 * y), ?_⟩
    field_simp
    rw [rhs] at hr eq
    linear_combination -4 * r * eq - 4 * (2 * x + A + r) * hr

theorem x_add (h : (curve A).Nonsingular x y) (k : (curve A).Nonsingular u v) (ne : x ≠ u) :
    X (Point.some _ _ h + Point.some _ _ k) = ((y - v) / (x - u)) ^ 2 - A - x - u := by
  rw [Point.add_of_X_ne ne, X, addX, slope_of_X_ne ne]
  simp [curve]

theorem x_sub (h : (curve A).Nonsingular x y) (k : (curve A).Nonsingular u v) (ne : x ≠ u) :
    X (Point.some _ _ h - Point.some _ _ k) = ((y + v) / (x - u)) ^ 2 - A - x - u := by
  rw [sub_eq_add_neg, Point.neg_some, x_add _ _ ne, negY, sub_neg_eq_add]

private theorem secant_pair (h : (curve A).Nonsingular x y) (k : (curve A).Nonsingular u v)
    (ne : x ≠ u) :
    PairRoots A x u (X (Point.some _ _ h - Point.some _ _ k))
      (X (Point.some _ _ h + Point.some _ _ k)) := by
  have a := equation.mp h.1
  have b := equation.mp k.1
  let B := (x * u + 1) * (x + u) + 2 * A * x * u
  have hd := sub_ne_zero.mpr ne
  have plus : X (Point.some _ _ h + Point.some _ _ k) * (x - u) ^ 2 = B - 2 * y * v := by
    rw [x_add h k ne]
    field_simp
    unfold B
    rw [rhs] at a b
    linear_combination a + b
  have minus : X (Point.some _ _ h - Point.some _ _ k) * (x - u) ^ 2 = B + 2 * y * v := by
    rw [x_sub h k ne]
    field_simp
    unfold B
    rw [rhs] at a b
    linear_combination a + b
  constructor
  · rw [add_mul, plus, minus]
    unfold B
    ring
  · apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    rw [mul_assoc _ (X (_ + _)) _, plus, mul_right_comm, minus,
      show (B + 2 * y * v) * (B - 2 * y * v) = B ^ 2 - 4 * y ^ 2 * v ^ 2 by ring, a, b]
    unfold B rhs
    ring

/-- Equation (8) holds for the two possible differences in the affine group. -/
theorem pair_roots {P Q : Points A} (hp : P ≠ 0) (hq : Q ≠ 0) (ne : X P ≠ X Q) :
    PairRoots A (X P) (X Q) (X (P - Q)) (X (P + Q)) := by
  cases P with
  | zero => contradiction
  | some x y h =>
    cases Q with
    | zero => contradiction
    | some u v k => exact secant_pair h k ne

end SQIsign.Hints
