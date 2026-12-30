module

public import Foundation.Isogeny.CSIDH.Protocol
import Mathlib.Tactic.Linarith

/-!
# A nontrivial split ideal for the entropy estimate

For p > 9 and 3 dividing p+1, the ideal (3, π − 1) is proper and cannot
be principal. This suffices to separate two consecutive exponents at
the starting curve under the given class-group correspondence.
-/

@[expose] public section

namespace SeaSign

open CSIDH

private theorem proper {p : Nat} (factor : 3 ∣ p + 1) : plus p 3 ≠ ⊤ := by
  have eq : (1 : ZMod 3) * 1 = ((-(p : ℤ) : ℤ) : ZMod 3) := by
    have h := (ZMod.natCast_eq_zero_iff (p + 1) 3).mpr factor
    push_cast at h ⊢
    rw [one_mul, eq_neg_iff_add_eq_zero, add_comm]
    exact h
  let f : CSIDH.Order p →+* ZMod 3 := Zsqrtd.lift ⟨1, eq⟩
  have e : f Zsqrtd.sqrtd = 1 := by
    change ((Zsqrtd.sqrtd : CSIDH.Order p).re : ZMod 3) +
      ((Zsqrtd.sqrtd : CSIDH.Order p).im : ZMod 3) * 1 = 1
    simp
  have le : plus p 3 ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, e, map_one, sub_self]
  intro h
  rw [h, top_le_iff] at le
  exact RingHom.ker_ne_top f le

private theorem unit {p : Nat} (large : 9 < p) (a : CSIDH.Order p)
    (h : plus p 3 = Ideal.span {a}) : IsUnit a := by
  have three : (3 : CSIDH.Order p) ∈ plus p 3 := Ideal.subset_span (by simp)
  have gen : Zsqrtd.sqrtd - (1 : CSIDH.Order p) ∈ plus p 3 := Ideal.subset_span (by simp)
  rw [h, Ideal.mem_span_singleton] at three gen
  have div : a.norm ∣ (9 : ℤ) := by
    obtain ⟨b, hb⟩ := three
    refine ⟨b.norm, ?_⟩
    rw [← Zsqrtd.norm_mul, ← hb]
    norm_num [Zsqrtd.norm_def]
  have real : a.im = 0 := by
    by_contra ne
    have hi : 1 ≤ a.im * a.im := Int.add_one_le_of_lt (mul_self_pos.mpr ne)
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 9) div
    rw [Zsqrtd.norm_def] at hle
    have hm : (p : ℤ) ≤ (p : ℤ) * (a.im * a.im) := le_mul_of_one_le_right (by omega) hi
    nlinarith [mul_self_nonneg a.re, show (9 : ℤ) < p by exact_mod_cast large]
  obtain ⟨b, hb⟩ := gen
  have h1 : a.re * b.im = 1 := by
    simpa [real] using congrArg Zsqrtd.im hb.symm
  apply (Zsqrtd.norm_eq_one_iff' (by omega) a).mp
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with hr | hr <;>
    simp [Zsqrtd.norm_def, real, hr]

/-- The degree-three ideal is a nonidentity element of the actual class group. -/
theorem nontrivial {p : Nat} [NeZero p] (large : 9 < p)
    (odd : Odd 3) (factor : 3 ∣ p + 1) :
    forward odd factor ≠ 1 := by
  intro h
  unfold forward at h
  obtain ⟨a, _, ha⟩ := (ClassGroup.mk_eq_one_of_coe_ideal
    (I' := plus p 3) (IsUnit.unit_spec _)).mp h
  exact proper factor (ha.trans (Ideal.span_singleton_eq_top.mpr (unit large a ha)))

end SeaSign
