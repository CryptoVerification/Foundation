module

public import Foundation.Isogeny.Quadratic
public import Foundation.Isogeny.CSIDH.Primality

/-!
# Checking public modular arithmetic with pairs of natural numbers
-/

@[expose] public section

namespace Isogeny

open Modulus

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

end Isogeny
