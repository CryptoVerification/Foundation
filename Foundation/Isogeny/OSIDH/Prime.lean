module

public import Foundation.Isogeny.OSIDH.Order
import Mathlib.Tactic.LinearCombination

/-!
# Horizontal classes in the Gaussian tower

For a chosen root a of −1 modulo q, the order generator f·i specializes to
±f·a. The two directed ideals multiply to (q) in the nonmaximal order itself.
-/

@[expose] public section

namespace OSIDH.Gaussian

open FractionalIdeal
open scoped nonZeroDivisors Pointwise
noncomputable section

/-- A split degree and a chosen orientation at conductor f. -/
structure Prime (f : ℕ) where
  /-- The horizontal prime degree. -/
  q : ℕ
  /-- Representative of a Gaussian square root of −1. -/
  a : ℕ
  /-- Prime-degree certificate. -/
  prime : q.Prime
  /-- Splitting in the maximal order. -/
  root : q ∣ a ^ 2 + 1
  /-- Distinct roots in the smaller order. -/
  distinct : q.Coprime (2 * f * a)

namespace Prime

variable {f : ℕ} (s : Prime f)

/-- Specialization at the chosen root. -/
def positive : Ideal (Order f) :=
  Ideal.span {(s.q : Order f), Zsqrtd.sqrtd - (f : Order f) * (s.a : Order f)}

/-- Specialization at the conjugate root. -/
def negative : Ideal (Order f) :=
  Ideal.span {(s.q : Order f), Zsqrtd.sqrtd + (f : Order f) * (s.a : Order f)}

theorem principal : s.positive * s.negative = Ideal.span {(s.q : Order f)} := by
  let q := (s.q : Order f)
  let t := (f : Order f) * s.a
  let z : Order f := Zsqrtd.sqrtd
  have he : z * z = -(f : Order f) ^ 2 := by
    unfold z
    rw [Zsqrtd.dmuld]
    push_cast
    rfl
  have rel : q ∣ (z - t) * (z + t) := by
    have e := Nat.cast_dvd_cast (α := Order f) s.root
    push_cast at e
    rw [show (z - t) * (z + t) = -((f : Order f) ^ 2 * ((s.a : Order f) ^ 2 + 1)) by
      unfold t
      linear_combination he, dvd_neg]
    exact dvd_mul_of_dvd_right e _
  apply le_antisymm
  · rw [positive, negative, Ideal.span_mul_span, Ideal.span_le]
    intro u hu
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl
    · exact dvd_mul_right _ _
    rcases hy with rfl | rfl
    · exact dvd_mul_left _ _
    exact rel
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := s.positive * s.negative
    have a : q ∈ s.positive := Ideal.subset_span (by simp [q])
    have b : q ∈ s.negative := Ideal.subset_span (by simp [q])
    have c : z - t ∈ s.positive := Ideal.subset_span (by simp [z, t])
    have e : z + t ∈ s.negative := Ideal.subset_span (by simp [z, t])
    have gcd := Nat.gcd_eq_gcd_ab s.q (2 * f * s.a)
    rw [s.distinct.gcd_eq_one] at gcd
    have eq := congrArg (Int.cast (R := Order f)) gcd
    push_cast at eq
    have h : ∃ u v : Order f, 1 = q * u + (2 * t) * v := by
      rw [mul_assoc (2 : Order f) (f : Order f)] at eq
      exact ⟨_, _, eq⟩
    obtain ⟨u, v, huv⟩ := h
    have ht := I.add_mem (I.mul_mem_left u (Ideal.mul_mem_mul a b))
      (I.mul_mem_left v (I.sub_mem (Ideal.mul_mem_mul a e) (Ideal.mul_mem_mul c b)))
    change q ∈ I
    convert ht using 1
    linear_combination q * huv

variable [NeZero f]

theorem units :
    IsUnit (s.positive : CSIDH.Fraction (f ^ 2)) ∧
      IsUnit (s.negative : CSIDH.Fraction (f ^ 2)) := by
  rw [← IsUnit.mul_iff, ← coeIdeal_mul, s.principal, coeIdeal_span_singleton]
  have hq : (s.q : Order f) ≠ 0 := Nat.cast_ne_zero.mpr s.prime.ne_zero
  have h := (IsFractionRing.injective (Order f) (FractionRing (Order f))).ne hq
  rw [map_zero] at h
  exact ⟨toPrincipalIdeal _ _ (Units.mk0 _ h), coe_toPrincipalIdeal _⟩

/-- Horizontal forward ideal class. -/
def forward : Group f := ClassGroup.mk _ s.units.1.unit

/-- Horizontal reverse ideal class. -/
def reverse : Group f := ClassGroup.mk _ s.units.2.unit

theorem inverse : s.reverse = s.forward⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [reverse, forward, ← map_mul]
  apply (ClassGroup.mk_eq_one_of_coe_ideal (I' := s.positive * s.negative) ?_).mpr
  · exact ⟨s.q, Nat.cast_ne_zero.mpr s.prime.ne_zero, s.principal⟩
  · rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, coeIdeal_mul, mul_comm]

end Prime
end
end OSIDH.Gaussian
