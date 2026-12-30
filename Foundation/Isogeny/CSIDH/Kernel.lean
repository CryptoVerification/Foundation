module

public import Foundation.Isogeny.CSIDH.Formula
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Independence of the rational generator

No public odd degree occurs twice in the group order. Quotienting by one cyclic
subgroup therefore annihilates every generator of the same order. This proves
permutation invariance of the kernel list with all multiplicities retained.
-/

@[expose] public section

namespace CSIDH.Parameters

variable (P : Parameters) {a : P.Curve} {i : Fin P.degrees.length}

theorem simple_factor {l : ℕ} (hl : l ∈ P.degrees) : ¬ l * l ∣ P.p + 1 := by
  obtain ⟨pr, odd⟩ := P.valid l hl
  rw [P.factors, ← List.prod_erase hl, mul_left_comm, mul_dvd_mul_iff_left pr.ne_zero]
  intro h
  rcases pr.dvd_mul.mp h with h | h
  · have h2 : l ∣ 2 := pr.dvd_of_dvd_pow (m := 2) (n := 2) h
    rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h2, Nat.odd_iff] at odd
    contradiction
  · obtain ⟨u, hu, hdu⟩ := (Prime.dvd_prod_iff pr.prime).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq pr (P.valid _ (List.mem_of_mem_erase hu)).1).mp hdu
    exact P.distinct.not_mem_erase (eq.symm ▸ hu)

theorem cyclic {R S : P.Point a} (hr : addOrderOf R = P.degrees.get i)
    (hs : addOrderOf S = P.degrees.get i) : S ∈ AddSubgroup.zmultiples R := by
  let H := AddSubgroup.zmultiples R
  let f := QuotientAddGroup.mk' H
  have h : addOrderOf (f S) ∣ P.degrees.get i := (addOrderOf_map_dvd f S).trans hs.dvd
  rcases (Nat.dvd_prime (P.valid _ (P.degrees.get_mem i)).1).mp h with one | eq
  · have hz : (1 : ℕ) • f S = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp one.dvd
    rw [one_smul] at hz
    exact (QuotientAddGroup.eq_zero_iff S).mp hz
  · exfalso
    apply P.simple_factor (P.degrees.get_mem i)
    rw [← P.group_order a, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H]
    have hc : Nat.card H = P.degrees.get i := (Nat.card_zmultiples R).trans hr
    rw [hc]
    apply mul_dvd_mul_right
    rw [← eq]
    exact addOrderOf_dvd_natCard _

private theorem enumeration {Y : Type} [AddGroup Y] [Finite Y] {R S : Y} {l : ℕ}
    (hr : addOrderOf R = l) (hs : addOrderOf S = l)
    (eq : AddSubgroup.zmultiples R = AddSubgroup.zmultiples S) :
    ((List.range l).map (· • R)).Perm ((List.range l).map (· • S)) := by
  classical
  have clean (T : Y) (ht : addOrderOf T = l) : ((List.range l).map (· • T)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy e
    rw [← ht] at hx hy
    exact nsmul_injOn_Iio_addOrderOf (x := T) (List.mem_range.mp hx) (List.mem_range.mp hy) e
  apply (List.perm_ext_iff_of_nodup (clean R hr) (clean S hs)).mpr
  intro y
  have e : y ∈ AddSubgroup.zmultiples R ↔ y ∈ AddSubgroup.zmultiples S := by rw [eq]
  simpa only [mem_zmultiples_iff_mem_range_addOrderOf, hr, hs, Finset.mem_image,
    Finset.mem_range, List.mem_map, List.mem_range] using e

theorem kernel_perm {R S : P.Point a} (hr : addOrderOf R = P.degrees.get i)
    (hs : addOrderOf S = P.degrees.get i) :
    (P.kernel R (P.degrees.get i)).Perm (P.kernel S (P.degrees.get i)) := by
  let : Finite (P.Point a) := Finite.of_injective _ (P.coordinates a).injective
  have e := enumeration hr hs (le_antisymm (AddSubgroup.zmultiples_le.mpr (P.cyclic hs hr))
    (AddSubgroup.zmultiples_le.mpr (P.cyclic hr hs)))
  have pos := (P.valid _ (P.degrees.get_mem i)).1.pos
  have r : List.range (P.degrees.get i) =
      0 :: (List.range (P.degrees.get i - 1)).map Nat.succ := by
    rw [← List.range_succ_eq_map, Nat.sub_add_cancel pos]
  rw [r, List.map_cons, List.map_cons, zero_nsmul, zero_nsmul] at e
  simpa only [kernel, List.map_map, Function.comp_def] using e.cons_inv.map P.abscissa

/-- The coefficient computed using any other rational generator is identical. -/
theorem quotient_independent {R : P.Point a} (hr : addOrderOf R = P.degrees.get i) :
    P.quotient i a = coefficient a.val (P.kernel R (P.degrees.get i)) := by
  have e := P.kernel_perm (P.generator a i).choose_spec hr
  rw [quotient_eq, coefficient, coefficient, e.prod_eq, traceSum, traceSum, (e.map _).sum_eq]

end CSIDH.Parameters
