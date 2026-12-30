module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Split ideals in the CSIDH order

Work directly in ℤ[√−p]. In particular no Dedekind assumption is made about this
order. The ideal product calculation supplies the required invertibility.
-/

@[expose] public section

namespace CSIDH

open scoped nonZeroDivisors Pointwise
open FractionalIdeal
noncomputable section

/-- The order ℤ[π] with π² = −p. -/
abbrev Order (p : ℕ) := Zsqrtd (-(p : ℤ))

variable (p : ℕ)

instance [NeZero p] : IsDomain (Order p) := by
  have h (n : ℤ) : -(p : ℤ) ≠ n * n := by
    have := mul_self_nonneg n
    have := NeZero.ne p
    omega
  let : NoZeroDivisors (Order p) := ⟨by
    intro a b hab
    rw [← Zsqrtd.norm_eq_zero h, Zsqrtd.norm_mul, mul_eq_zero,
      Zsqrtd.norm_eq_zero h, Zsqrtd.norm_eq_zero h] at hab
    exact hab⟩
  exact NoZeroDivisors.to_isDomain _

/-- The positive step ideal (ℓ, π − 1). -/
def plus (l : ℕ) : Ideal (Order p) := Ideal.span {(l : Order p), Zsqrtd.sqrtd - 1}

/-- The inverse direction (ℓ, π + 1). -/
def minus (l : ℕ) : Ideal (Order p) := Ideal.span {(l : Order p), Zsqrtd.sqrtd + 1}

variable {p} {l : ℕ}

/-- The two ideals multiply to (ℓ) for each odd factor of p + 1. -/
theorem split (odd : Odd l) (factor : l ∣ p + 1) :
    plus p l * minus p l = Ideal.span {(l : Order p)} := by
  let π : Order p := Zsqrtd.sqrtd
  have rel : (π - 1) * (π + 1) = -((p + 1 : ℕ) : Order p) := by
    rw [show (π - 1) * (π + 1) = π * π - 1 by ring,
      show π * π = ((-(p : ℤ) : ℤ) : Order p) from Zsqrtd.dmuld]
    push_cast
    ring
  apply le_antisymm
  · rw [plus, minus, Ideal.span_mul_span, Ideal.span_le]
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl
    · exact dvd_mul_right _ _
    rcases hb with rfl | rfl
    · exact dvd_mul_left _ _
    change (l : Order p) ∣ (π - 1) * (π + 1)
    rw [rel, dvd_neg]
    exact Nat.cast_dvd_cast factor
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := plus p l * minus p l
    have a : (l : Order p) ∈ plus p l := Ideal.subset_span (by simp)
    have b : (l : Order p) ∈ minus p l := Ideal.subset_span (by simp)
    have c : π - 1 ∈ plus p l := Ideal.subset_span (by simp [π])
    have e : π + 1 ∈ minus p l := Ideal.subset_span (by simp [π])
    obtain ⟨k, hk⟩ := odd
    have t := I.sub_mem (Ideal.mul_mem_mul a b)
      (I.mul_mem_left (k : Order p) (I.sub_mem (Ideal.mul_mem_mul a e) (Ideal.mul_mem_mul c b)))
    change (l : Order p) ∈ I
    convert t using 1
    rw [hk]
    push_cast
    ring

/-- Fractional ideals in the fraction field of the order. -/
abbrev Fraction (p : ℕ) [NeZero p] := FractionalIdeal (Order p)⁰ (FractionRing (Order p))

variable [NeZero p]

theorem invertible (odd : Odd l) (factor : l ∣ p + 1) :
    IsUnit (plus p l : Fraction p) ∧ IsUnit (minus p l : Fraction p) := by
  rw [← IsUnit.mul_iff, ← coeIdeal_mul, split odd factor, coeIdeal_span_singleton]
  have hl : (l : Order p) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨k, hk⟩ := odd; omega)
  have h := (IsFractionRing.injective (Order p) (FractionRing (Order p))).ne hl
  rw [map_zero] at h
  exact ⟨toPrincipalIdeal _ _ (Units.mk0 _ h), coe_toPrincipalIdeal _⟩

/-- Class of a positive step. -/
def forward (odd : Odd l) (factor : l ∣ p + 1) : ClassGroup (Order p) :=
  ClassGroup.mk _ (invertible odd factor).1.unit

/-- Class of a negative step. -/
def backward (odd : Odd l) (factor : l ∣ p + 1) : ClassGroup (Order p) :=
  ClassGroup.mk _ (invertible odd factor).2.unit

/-- The two directed steps are inverse in the actual ideal class group. -/
theorem inverse (odd : Odd l) (factor : l ∣ p + 1) :
    backward odd factor = (forward odd factor)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [backward, forward, ← map_mul]
  apply (ClassGroup.mk_eq_one_of_coe_ideal (I' := plus p l * minus p l) ?_).mpr
  · exact ⟨l, Nat.cast_ne_zero.mpr (by obtain ⟨k, hk⟩ := odd; omega), split odd factor⟩
  · rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, coeIdeal_mul, mul_comm]

end
end CSIDH
