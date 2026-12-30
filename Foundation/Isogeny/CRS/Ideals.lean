module

public import Foundation.Isogeny.CSIDH.Ideals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ordinary Frobenius and split prime ideals

For an even nonzero trace 2u write π = u + f√−D, with norm p = u² + f²D.
The two ideals above an Elkies prime are inverse in the Picard group.
-/

@[expose] public section

namespace CRS

open scoped nonZeroDivisors Pointwise
open FractionalIdeal
noncomputable section

/-- Parameters for the quadratic order used by an ordinary isogeny graph. -/
structure Parameters where
  /-- Field characteristic. -/
  p : ℕ
  /-- Half the trace of Frobenius. -/
  u : ℤ
  /-- Positive imaginary radicand. -/
  D : ℕ
  /-- Index in the chosen order. -/
  f : ℕ
  /-- Prime field. -/
  prime : p.Prime
  /-- Short Weierstrass models are available. -/
  large : 3 < p
  /-- Negative discriminant. -/
  positive : 0 < D
  /-- The order generator is not rational. -/
  index : 0 < f
  /-- Norm identity. -/
  norm : u ^ 2 + (f : ℤ) ^ 2 * D = p
  /-- The trace is not divisible by the characteristic. -/
  ordinary : ¬ (p : ℤ) ∣ 2 * u

instance (P : Parameters) : Fact P.p.Prime := ⟨P.prime⟩
instance (P : Parameters) : NeZero P.D := ⟨P.positive.ne'⟩

namespace Parameters

variable (P : Parameters)

/-- The quadratic order containing Frobenius. -/
abbrev Ring := CSIDH.Order P.D

/-- Group of invertible ideal classes of the chosen order. -/
abbrev Group := ClassGroup P.Ring

/-- The algebraic Frobenius in this order. -/
def frobenius : P.Ring := (P.u : P.Ring) + (P.f : P.Ring) * Zsqrtd.sqrtd

theorem characteristic : P.frobenius ^ 2 - 2 * (P.u : P.Ring) * P.frobenius + P.p = 0 := by
  have h := congrArg (Int.cast (R := P.Ring)) P.norm
  push_cast at h
  rw [← h, frobenius]
  have rel : (Zsqrtd.sqrtd : P.Ring) ^ 2 = -(P.D : P.Ring) := by
    rw [sq, Zsqrtd.dmuld]
    push_cast
    rfl
  linear_combination (P.f : P.Ring) ^ 2 * rel

/-- The ideal (ℓ,π−λ). -/
def ideal (l : ℕ) (a : ℤ) : Ideal P.Ring := Ideal.span {(l : P.Ring), P.frobenius - a}

end Parameters

/-- A split prime with distinct roots modulo ℓ. Representatives need not be canonical. -/
structure Split (P : Parameters) where
  /-- Elkies prime. -/
  l : ℕ
  /-- Positive eigenvalue. -/
  a : ℤ
  /-- Reverse eigenvalue. -/
  b : ℤ
  /-- Degree is prime. -/
  prime : l.Prime
  /-- Equality of traces modulo ℓ. -/
  sum : (l : ℤ) ∣ a + b - 2 * P.u
  /-- Equality of norms modulo ℓ. -/
  product : (l : ℤ) ∣ a * b - P.p
  /-- Distinct eigenvalues. -/
  distinct : Int.gcd l (a - b) = 1

namespace Split

variable {P : Parameters} (s : Split P)

theorem roots : (s.l : ℤ) ∣ s.a ^ 2 - 2 * P.u * s.a + P.p ∧
    (s.l : ℤ) ∣ s.b ^ 2 - 2 * P.u * s.b + P.p := by
  have e (x : ℤ) := dvd_sub (dvd_mul_of_dvd_left s.sum x) s.product
  constructor
  · convert! e s.a using 1
    ring
  · convert! e s.b using 1
    ring

theorem principal :
    P.ideal s.l s.a * P.ideal s.l s.b = Ideal.span {(s.l : P.Ring)} := by
  let π := P.frobenius
  let l := (s.l : P.Ring)
  let a := (s.a : P.Ring)
  let b := (s.b : P.Ring)
  have rel : l ∣ (π - a) * (π - b) := by
    have d := Int.cast_dvd_cast (α := P.Ring) _ _ s.sum
    have e := Int.cast_dvd_cast (α := P.Ring) _ _ s.product
    push_cast at d e
    convert dvd_sub e (dvd_mul_of_dvd_left d π) using 1
    unfold π a b
    linear_combination P.characteristic
  apply le_antisymm
  · rw [Parameters.ideal, Parameters.ideal, Ideal.span_mul_span, Ideal.span_le]
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
    rcases hy with rfl | rfl
    · exact dvd_mul_right _ _
    rcases hz with rfl | rfl
    · exact dvd_mul_left _ _
    exact rel
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := P.ideal s.l s.a * P.ideal s.l s.b
    have ha : l ∈ P.ideal s.l s.a := Ideal.subset_span (by simp [l])
    have hb : l ∈ P.ideal s.l s.b := Ideal.subset_span (by simp [l])
    have hc : π - a ∈ P.ideal s.l s.a := Ideal.subset_span (by simp [π, a])
    have hd : π - b ∈ P.ideal s.l s.b := Ideal.subset_span (by simp [π, b])
    have he := Int.gcd_eq_gcd_ab s.l (s.a - s.b)
    rw [s.distinct] at he
    have hf := congrArg (Int.cast (R := P.Ring)) he
    push_cast at hf
    have h : ∃ u v : P.Ring, 1 = l * u + (a - b) * v := ⟨_, _, hf⟩
    obtain ⟨u, v, huv⟩ := h
    have ht := I.add_mem (I.mul_mem_left u (Ideal.mul_mem_mul ha hb))
      (I.mul_mem_left v (I.sub_mem (Ideal.mul_mem_mul ha hd) (Ideal.mul_mem_mul hc hb)))
    change l ∈ I
    convert ht using 1
    linear_combination l * huv

/-- Both directions give invertible fractional ideals, even in a nonmaximal order. -/
theorem units :
    IsUnit (P.ideal s.l s.a : CSIDH.Fraction P.D) ∧
    IsUnit (P.ideal s.l s.b : CSIDH.Fraction P.D) := by
  rw [← IsUnit.mul_iff, ← coeIdeal_mul, s.principal, coeIdeal_span_singleton]
  have hl : (s.l : P.Ring) ≠ 0 := Nat.cast_ne_zero.mpr s.prime.ne_zero
  have h := (IsFractionRing.injective P.Ring (FractionRing P.Ring)).ne hl
  rw [map_zero] at h
  exact ⟨toPrincipalIdeal _ _ (Units.mk0 _ h), coe_toPrincipalIdeal _⟩

/-- Forward walk class. -/
def forward : P.Group := ClassGroup.mk _ s.units.1.unit

/-- Reverse walk class. -/
def reverse : P.Group := ClassGroup.mk _ s.units.2.unit

theorem inverse : s.reverse = s.forward⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [reverse, forward, ← map_mul]
  apply (ClassGroup.mk_eq_one_of_coe_ideal
    (I' := P.ideal s.l s.a * P.ideal s.l s.b) ?_).mpr
  · exact ⟨s.l, Nat.cast_ne_zero.mpr s.prime.ne_zero, s.principal⟩
  · rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, coeIdeal_mul, mul_comm]

end Split
end
end CRS
