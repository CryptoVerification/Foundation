module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Data.List.Prime

/-!
# Primality certificate for the public CSIDH and CRS moduli

The published factorization concerns p + 1. The certificate exhibits order p + 1 in
a quadratic algebra modulo any prime divisor q of p. Since that algebra has q²
elements, a composite p would contradict the bound for its smallest prime divisor.
-/

@[expose] public section

namespace CSIDH.Certificate

variable (d : ℕ)

/-- Modular product of two pairs in the basis 1, i with i² = −d. -/
def mul (n : ℕ) (x y : ℕ × ℕ) :=
  ((x.1 * y.1 + (n - d) * x.2 * y.2) % n, (x.1 * y.2 + x.2 * y.1) % n)

/-- Binary powering with an explicit exponent bit budget. -/
def power (n : ℕ) (x : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | k + 1, e =>
    let u := power n x k (e / 2)
    let v := mul d n u u
    if e % 2 = 0 then v else mul d n x v

variable {n q : ℕ}

/-- Quadratic algebra used for the cardinality bound. -/
abbrev Quad (q : ℕ) := QuadraticAlgebra (ZMod q) (-(d : ZMod q)) 0

/-- Interpret modular representatives at a divisor of the modulus. -/
def read (q : ℕ) (x : ℕ × ℕ) : Quad d q := ⟨x.1, x.2⟩

private theorem reduce (div : q ∣ n) (a : ℕ) :
    ((a % n : ℕ) : ZMod q) = (a : ZMod q) := by
  have e := congrArg (Nat.cast (R := ZMod q)) (Nat.mod_add_div a n)
  rwa [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr div,
    zero_mul, add_zero] at e

theorem read_mul (pos : d ≤ n) (div : q ∣ n) (x y : ℕ × ℕ) :
    read d q (mul d n x y) = read d q x * read d q y := by
  ext <;> simp only [read, mul, reduce div, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub pos, (ZMod.natCast_eq_zero_iff _ _).mpr div,
    zero_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]

theorem read_power (pos : d ≤ n) (div : q ∣ n) (x : ℕ × ℕ) (k e : ℕ) (fits : e < 2 ^ k) :
    read d q (power d n x k e) = read d q x ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simp at fits; exact fits
    rw [this, power, pow_zero]
    ext <;> simp [read] <;> rfl
  | succ k ih =>
    rw [pow_succ] at fits
    have hrec := ih (e / 2) (by omega)
    simp only [power]
    split
    · rw [read_mul d pos div, hrec, ← pow_add]
      congr 1
      omega
    · rw [read_mul d pos div, read_mul d pos div, hrec, ← pow_add, ← pow_succ']
      congr 1
      omega

/-- Each factor test excludes one proper divisor of the claimed order. -/
def test (n k : ℕ) (x : ℕ × ℕ) (l : ℕ) :=
  Nat.gcd ((power d n x k ((n + 1) / l)).1 + n - 1) n == 1

/-- A checked certificate using the public prime factors of n + 1. -/
theorem prime (k : ℕ) (x : ℕ × ℕ) (factors : List ℕ)
    (large : 1 < n) (le : d ≤ n) (fits : n + 1 < 2 ^ k)
    (complete : ∀ l, Nat.Prime l → l ∣ n + 1 → l ∈ factors)
    (full : power d n x k (n + 1) = (1, 0))
    (tests : factors.all (test d n k x) = true) : Nat.Prime n := by
  by_contra bad
  let q := n.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have div : q ∣ n := Nat.minFac_dvd _
  have pos : 0 < n := by omega
  let : Fact q.Prime := ⟨hq⟩
  have hfull : read d q x ^ (n + 1) = 1 := by
    rw [← read_power d le div x k _ fits, full]
    ext <;> simp [read] <;> rfl
  have smaller (l : ℕ) (pr : Nat.Prime l) (hl : l ∣ n + 1) :
      read d q x ^ ((n + 1) / l) ≠ 1 := by
    have cop := List.all_eq_true.mp tests l (complete l pr hl)
    rw [test, beq_iff_eq] at cop
    let t := (power d n x k ((n + 1) / l)).1
    have unit : IsUnit ((t + n - 1 : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.of_dvd_right div cop)
    intro he
    rw [← read_power d le div x k _ (lt_of_le_of_lt (Nat.div_le_self _ _) fits)] at he
    have ht : (t : ZMod q) = 1 := congrArg QuadraticAlgebra.re he
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add, ht,
      (ZMod.natCast_eq_zero_iff n q).mpr div, add_zero, sub_self] at unit
    exact unit.ne_zero rfl
  have ho := orderOf_eq_of_pow_and_pow_div_prime (Nat.succ_pos _) hfull smaller
  let E : Quad d q ≃ ZMod q × ZMod q := QuadraticAlgebra.equivProd _ _
  let : Fintype (Quad d q) := Fintype.ofEquiv _ E.symm
  have h := orderOf_le_card_univ (x := read d q x)
  rw [ho, Fintype.card_congr E, Fintype.card_prod, ZMod.card, ← sq] at h
  exact Nat.not_succ_le_self _ (h.trans (Nat.minFac_sq_le_self pos bad))

end CSIDH.Certificate
