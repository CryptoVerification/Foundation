module

public import Foundation.Isogeny.SIKE.Public.Curve

/-!
# Kernel-checkable certificates for the public coordinate tables

The table holds natural representatives, including the published y-coordinates.
Every modular arithmetic operation is related to the quadratic field.
-/

@[expose] public section

open Isogeny

namespace SIKE.Public

open Isogeny.Modulus WeierstrassCurve.Affine

/-- Base-2³² words in the order printed in the specification. -/
def words (xs : List Nat) : Nat := xs.foldl (fun a b => a * 2 ^ 32 + b) 0

/-- Real and imaginary coefficients of one field element. -/
abbrev Pair := Nat × Nat

namespace Pair

variable (p : Nat)

/-- Interpret both components in the quadratic field. -/
def read (x : Pair) : K p := ⟨x.1, x.2⟩

/-- Addition of coefficient pairs. -/
def add (x y : Pair) : Pair := ((x.1 + y.1) % p, (x.2 + y.2) % p)

/-- Subtraction with a nonnegative intermediate. -/
def sub (x y : Pair) : Pair :=
  ((x.1 + (p - 1) * y.1) % p, (x.2 + (p - 1) * y.2) % p)

/-- Multiplication using i² = −1. -/
def mul (x y : Pair) : Pair := CSIDH.Certificate.mul 1 p x y

/-- Squaring. -/
def sqr (x : Pair) : Pair := mul p x x

/-- Scale both coefficients by the same natural number. -/
def times (a : Nat) (x : Pair) : Pair := ((a * x.1) % p, (a * x.2) % p)

/-- Tests a canonical representative. -/
def canonical (x : Pair) : Bool := x.1 < p && x.2 < p

/-- Checks that at least one coefficient survives reduction modulo p. -/
def nz (x : Pair) : Bool := x.1 % p != 0 || x.2 % p != 0

theorem read_add (x y : Pair) : read p (add p x y) = read p x + read p y := by
  ext <;> simp [read, add]

theorem read_nat (a : Nat) : read p (a, 0) = a := by
  ext <;> simp [read]

variable [m : Modulus p]

theorem read_sub (x y : Pair) : read p (sub p x y) = read p x - read p y := by
  have le := m.prime.one_lt.le
  ext <;> simp [read, sub, Nat.cast_sub le, sub_eq_add_neg]

theorem read_mul (x y : Pair) : read p (mul p x y) = read p x * read p y := by
  have le := m.prime.one_lt.le
  ext <;> simp [read, mul, CSIDH.Certificate.mul, Nat.cast_sub le]

theorem read_sqr (x : Pair) : read p (sqr p x) = read p x ^ 2 := by
  rw [sqr, read_mul, pow_two]

theorem read_times (a : Nat) (x : Pair) :
    read p (times p a x) = (a : K p) * read p x := by
  ext <;> simp [read, times]

theorem nonzero {x : Pair} (h : nz p x = true) : read p x ≠ 0 := by
  intro e
  have h1 := congrArg QuadraticAlgebra.re e
  have h2 := congrArg QuadraticAlgebra.im e
  simp only [read, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at h1 h2
  simp [nz, h1, h2] at h

end Pair

/-- An uncompressed public basis from section 1.6. The last coordinate
specifies the relative signs of the two points. -/
structure Table where
  /-- x(P). -/
  x : Pair
  /-- y(P). -/
  u : Pair
  /-- x(Q). -/
  y : Pair
  /-- y(Q). -/
  v : Pair
  /-- x(P−Q). -/
  z : Pair

namespace Table

open Pair
variable (T : Table) (p : Nat)

/-- Coordinate check with no inversion. -/
def equationTest (x u : Pair) : Bool :=
  sqr p u == add p (add p (mul p (sqr p x) x) (times p 6 (sqr p x))) x

/-- Complete affine and difference checks, including every denominator. -/
def check : Bool :=
  [T.x, T.u, T.y, T.v, T.z].all (canonical p) &&
  nz p T.x && nz p T.y && nz p T.z && nz p (sub p T.x T.y) &&
  equationTest p T.x T.u && equationTest p T.y T.v &&
  sqr p (add p T.u T.v) == mul p (add p (add p (add p T.z (6, 0)) T.x) T.y)
    (sqr p (sub p T.x T.y))

/-- The published uncompressed packet. -/
def packet : SIDH.Triple (K p) := (read p T.x, read p T.y, read p T.z)

variable [Modulus p]

/-- Results of the table check expressed over the field. -/
structure Valid : Prop where
  /-- Each representative is in range. -/
  bounds : ∀ x ∈ [T.x, T.u, T.y, T.v, T.z], x.1 < p ∧ x.2 < p
  /-- First point on E₀. -/
  left : (curve (K p)).Nonsingular (read p T.x) (read p T.u)
  /-- Second point on E₀. -/
  right : (curve (K p)).Nonsingular (read p T.y) (read p T.v)
  /-- The rational difference formula has nonzero denominator. -/
  distinct : read p T.x ≠ read p T.y
  /-- The chord realizes the third coordinate. -/
  difference : Difference (read p T.x) (read p T.u) (read p T.y) (read p T.v) (read p T.z)
  /-- The SIKE coefficient decoder returns the original curve. -/
  restore : SIDH.cfpk (T.packet p) = some 6

private theorem test {x u : Pair} (h : equationTest p x u = true) :
    read p u ^ 2 = rhs (read p x) := by
  rw [equationTest, beq_iff_eq] at h
  have e := congrArg (read p) h
  simp only [read_add, read_mul, read_times, read_sqr, Nat.cast_ofNat] at e
  rw [rhs, pow_succ (read p x) 2]
  exact e

theorem valid (h : T.check p = true) : T.Valid p := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨bounds, hx⟩, hy⟩, hz⟩, ne⟩, f⟩, g⟩, e⟩ := h
  have hn := nonzero p ne
  rw [read_sub, sub_ne_zero] at hn
  have d := congrArg (read p) e
  simp only [read_add, read_mul, read_sqr, read_sub, read_nat, Nat.cast_ofNat] at d
  have hd : Difference (read p T.x) (read p T.u) (read p T.y) (read p T.v) (read p T.z) := d
  refine ⟨?_, nonsingular (odd p) (test p f), nonsingular (odd p) (test p g), hn, hd,
    hd.restore (odd p) hn (nonzero p hx) (nonzero p hy) (nonzero p hz) (test p f) (test p g)⟩
  intro x hx
  simpa [canonical] using bounds x hx

variable {T p}

/-- The published affine P as a point in mathlib's group. -/
def Valid.first (h : T.Valid p) : Points (K p) := .some _ _ h.left

/-- The published affine Q as a point in mathlib's group. -/
def Valid.second (h : T.Valid p) : Points (K p) := .some _ _ h.right

theorem Valid.packet (h : T.Valid p) :
    (xCoord h.first, xCoord h.second, xCoord (h.first - h.second)) =
      (some (read p T.x), some (read p T.y), some (read p T.z)) := by
  rw [show xCoord (h.first - h.second) = _ from h.difference.point h.distinct h.left h.right]
  rfl

end Table
end SIKE.Public
