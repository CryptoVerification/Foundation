module

public import Foundation.Isogeny.SQIsign.Hints.Curve
public import Foundation.Isogeny.SQIsign.Curves
public import Foundation.Isogeny.Pair
public import Foundation.Isogeny.Torsion.Independent
public import Foundation.Isogeny.SIDH.Kernel

/-!
# Certifying the public SQIsign starting basis

Homogeneous doubling on the starting curve with A = 0. The computational
test works on natural numbers while its meaning uses the affine group.
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Isogeny.Pair Hints WeierstrassCurve.Affine

/-- Homogeneous coordinates in the quadratic field. -/
abbrev XZ := Pair × Pair

variable (p : Nat)

/-- Specialize doubling to y² = x³ + x. -/
def twice (a : XZ) : XZ :=
  let u := sqr p a.1
  let v := sqr p a.2
  (sqr p (sub p u v), times p 4 (mul p (mul p a.1 a.2) (add p u v)))

/-- Compute the coordinates after k doublings. -/
def iterate (x : Pair) : Nat → XZ
  | 0 => (x, (1, 0))
  | k + 1 => twice p (iterate x k)

variable {p} [Modulus p]

/-- The denominator may vanish only at infinity for a well-formed final certificate.
Intermediate zero pairs are harmless since they remain zero. -/
structure Represents (P : Points (0 : K p)) (a : XZ) : Prop where
  /-- Infinity forces a vanishing denominator. -/
  inf : P = 0 → read p a.2 = 0
  /-- Finite points give the affine abscissa. -/
  coord : P ≠ 0 → read p a.1 = X P * read p a.2

theorem Represents.double {P : Points (0 : K p)} {a : XZ} (h : Represents P a) :
    Represents ((2 : Nat) • P) (twice p a) := by
  cases P with
  | zero =>
    have e := h.inf rfl
    constructor
    · simp [twice, read_times, read_mul, e]
    · intro ne
      change (2 : Nat) • (0 : Points (0 : K p)) ≠ 0 at ne
      exact (ne (by rw [two_smul, zero_add])).elim
  | some x y cert =>
    have e : read p a.1 = x * read p a.2 := h.coord (by simp)
    have eq : read p (twice p a).2 = (4 * rhs 0 x) * read p a.2 ^ 4 := by
      simp only [twice, read_times, read_mul, read_add, read_sqr, e, rhs]
      ring
    constructor
    · intro z
      rw [eq, ← equation.mp cert.1, (two_y cert).mp z]
      ring
    · intro ne
      have hy := mt (two_y cert).mpr ne
      have odd := Modulus.odd p
      have nz : 4 * rhs 0 x ≠ 0 := by
        rw [← equation.mp cert.1, show (4 : K p) = 2 ^ 2 by ring]
        exact mul_ne_zero (pow_ne_zero _ odd) (pow_ne_zero _ hy)
      rw [double_eq cert hy, eq, ← mul_assoc, div_mul_cancel₀ _ nz]
      simp only [twice, read_sqr, read_sub, e]
      ring

theorem represents {x : Pair} {y : K p} (h : (curve 0).Nonsingular (read p x) y) (k : Nat) :
    Represents ((2 ^ k : Nat) • Point.some _ _ h) (iterate p x k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    constructor
    · simp
    · intro _
      change read p x = read p x * read p (1, 0)
      simp [read_nat]
  | succ k ih =>
    rw [pow_succ', mul_smul]
    exact ih.double

/-- A nonzero denominator certifies a finite point. -/
theorem Represents.finite {P : Points (0 : K p)} {a : XZ} (h : Represents P a)
    (ok : nz p a.2 = true) : P ≠ 0 := fun e => nonzero p ok (h.inf e)

theorem Represents.zero {P : Points (0 : K p)} {a : XZ} (h : Represents P a)
    (ok : nz p a.1 = true) (z : a.2 = (0, 0)) : P = 0 := by
  by_contra ne
  have e := h.coord ne
  apply nonzero p ok
  rw [e, z, read_nat, Nat.cast_zero, mul_zero]

end SQIsign.Base
