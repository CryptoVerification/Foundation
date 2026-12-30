module

public import Foundation.Isogeny.SQIsign.Hints.Dual
public import Foundation.Isogeny.Torsion.Full
public import Foundation.Isogeny.Torsion.Independent
public import Foundation.Isogeny.SIDH.Packet
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination

/-!
# Rational torsion assumptions for the public Montgomery curve

A group of order (p+1)² and exponent dividing p+1 has full rational
two-power torsion here. We derive the halving criterion and splitting
of the cubic without assuming a pre-existing basis.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus
open Isogeny.Torsion (RankTwo Killed splitLayer)

section Group

variable {G : Type} [AddCommGroup G] {f c : Nat}

private theorem odd_image (kill : ∀ P : G, (2 ^ f * c : Nat) • P = 0) (hc : Odd c)
    [Finite G] (u : G →+ G) (hu : ∀ P, u P = (2 ^ f : Nat) • P) :
    Odd (Nat.card u.range) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  obtain ⟨P, hp⟩ := exists_prime_addOrderOf_dvd_card' 2 h
  have e : c • P = 0 := by
    apply Subtype.ext
    obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.mp P.property
    change c • P.val = 0
    rw [← hx, hu, ← mul_smul, Nat.mul_comm, kill]
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e
  rw [hp] at dvd
  exact Nat.not_even_iff_odd.mpr hc (even_iff_two_dvd.mpr dvd)

/-- Cauchy's theorem and the one-layer bound suffice to count the two-primary part. -/
theorem torsion_count (size : Nat.card G = (2 ^ f * c) ^ 2)
    (kill : ∀ P : G, (2 ^ f * c : Nat) • P = 0) (hc : Odd c) (rank : RankTwo G 2) :
    Nat.card (Killed G (2 ^ f)) = (2 ^ f) ^ 2 := by
  have hpos : c ≠ 0 := by obtain ⟨k, e⟩ := hc; omega
  have : Nonempty (Killed G (2 ^ f)) := ⟨⟨0, nsmul_zero _⟩⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [size]; positivity)
  let u : G →+ G := AddMonoidHom.mk' (fun P => (2 ^ f : Nat) • P) (fun P Q => smul_add _ P Q)
  have cop := Nat.coprime_two_left.mpr (odd_image kill hc u (fun _ => rfl))
  have eq := u.ker.card_mul_index
  rw [AddSubgroup.index_ker, size, mul_pow] at eq
  have dvd := ((cop.pow_left f).pow_left 2).dvd_of_dvd_mul_right
    (show (2 ^ f) ^ 2 ∣ Nat.card u.ker * Nat.card u.range by rw [eq]; exact dvd_mul_right _ _)
  exact le_antisymm (rank.pow f).2 (Nat.le_of_dvd Nat.card_pos dvd)

/-- On a group with full two-primary cardinality, multiplication by two maps
the largest two-power subgroup onto the preceding one. -/
theorem half (count : Nat.card (Killed G (2 ^ (f + 1))) = (2 ^ (f + 1)) ^ 2)
    (rank : RankTwo G 2) {P : G} (h : (2 ^ f * c : Nat) • P = 0) (hc : Odd c) :
    ∃ Q, (2 : Nat) • Q = P := by
  let i := splitLayer (G := G) (2 ^ f) 2
  have := rank.1
  have := (rank.pow f).1
  rw [pow_succ] at count
  have bij : Function.Bijective i := by
    refine (Nat.bijective_iff_injective_and_card _).mpr
      ⟨i.injective, le_antisymm (Nat.card_le_card_of_injective _ i.injective) ?_⟩
    rw [Nat.card_prod, count, mul_pow]
    exact Nat.mul_le_mul (rank.pow f).2 rank.2
  rw [mul_smul] at h
  obtain ⟨Q, e⟩ := bij.surjective (⟨c • P, h⟩, ⟨0, nsmul_zero _⟩)
  have q : (2 : Nat) • Q.val = c • P := congrArg (fun z => z.1.val) e
  obtain ⟨k, hk⟩ := hc
  exact ⟨Q.val - k • P, by rw [smul_sub, q, hk, add_smul, mul_smul, one_smul,
    add_comm, add_sub_cancel_right]⟩

private theorem count_two (count : Nat.card (Killed G (2 ^ (f + 1))) = (2 ^ (f + 1)) ^ 2)
    (rank : RankTwo G 2) : 4 ≤ Nat.card (Killed G 2) := by
  let i := splitLayer (G := G) (2 ^ f) 2
  have := rank.1
  have := (rank.pow f).1
  have ineq := Nat.card_le_card_of_injective _ i.injective
  rw [pow_succ] at count
  rw [Nat.card_prod, count, mul_pow] at ineq
  exact Nat.le_of_mul_le_mul_left (ineq.trans
    (Nat.mul_le_mul_right _ (rank.pow f).2)) (by positivity)

end Group

variable {p : Nat} [m : Modulus p] {A : K p} {k c : Nat}

/-- Arithmetic assumptions on the rational groups of the source and its quotient. -/
structure Maximal (A : K p) (k c : Nat) : Prop where
  /-- Smooth Montgomery coefficient. -/
  regular : A ^ 2 ≠ 4
  /-- The source group has the maximal number of points. -/
  size : Nat.card (Points A) = (p + 1) ^ 2
  /-- Exponent bound on the source group. -/
  source : ∀ P : Points A, (p + 1) • P = 0
  /-- Exponent bound after quotient by the point at x = 0. -/
  target : ∀ U : Other A, (p + 1) • U = 0
  /-- The full exponent in the specification is k+1. -/
  factor : p + 1 = 2 ^ (k + 1) * c
  /-- The cofactor is odd. -/
  odd_part : Odd c
  /-- The three parameter sets have at least three two-adic bits. -/
  large : 2 ≤ k

namespace Maximal

variable (M : Maximal A k c)
include M

theorem modulus : p % 8 = 7 := by
  have h : 8 ∣ p + 1 := by
    rw [M.factor]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ k + 1 by have := M.large; omega)) _
  omega

theorem kill (P : Points A) : (2 ^ (k + 1) * c : Nat) • P = 0 := by
  rw [← M.factor, M.source]

theorem count : Nat.card (Killed (Points A) (2 ^ (k + 1))) = (2 ^ (k + 1)) ^ 2 :=
  torsion_count (by rw [M.size, M.factor]) M.kill M.odd_part (Torsion.doubling A (odd p))

theorem divisible {P : Points A} (h : (2 ^ k * c : Nat) • P = 0) :
    ∃ Q, (2 : Nat) • Q = P :=
  half M.count (Torsion.doubling A (odd p)) h M.odd_part

theorem split : ∃ r s, Split A r s := by
  have exists_point : ∃ P : Killed (Points A) 2, X P.val ≠ 0 := by
    by_contra! h
    have rank : RankTwo (Points A) 2 := Torsion.doubling A (odd p)
    let label (P : Killed (Points A) 2) := decide (P.val = 0)
    have inj : Function.Injective label := by
      intro P Q eq
      unfold label at eq
      rw [decide_eq_decide] at eq
      apply Subtype.ext
      by_cases hp : P.val = 0
      · rw [hp, eq.mp hp]
      · rw [x_zero M.regular hp (h P), x_zero M.regular (mt eq.mpr hp) (h Q)]
    have le := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at le
    have := count_two M.count rank
    omega
  obtain ⟨⟨P, hp⟩, hx⟩ := exists_point
  cases P with
  | zero => exact False.elim (hx rfl)
  | some x y h =>
    have eq := equation.mp h.1
    rw [(two_y h).mp hp, zero_pow (by decide : 2 ≠ 0), rhs] at eq
    have e := (mul_eq_zero.mp eq.symm).resolve_left hx
    refine ⟨x, -A - x, ?_, ?_, ?_⟩
    · ring
    · linear_combination -e
    · intro ne
      apply M.regular
      linear_combination (A + 2 * x) * ne - 4 * e

end Maximal
end SQIsign.Hints
