module

public import Foundation.Isogeny.CSIDH.Curves
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Sigma

/-!
# Rational kernels on the Montgomery curves

The check on coefficients implies the order of mathlib's actual group of rational
points. Each public degree admits a generator, and away from the identity all
abscissas in its cyclic subgroup are nonzero.
-/

@[expose] public section

namespace CSIDH.Parameters

open WeierstrassCurve.Affine
noncomputable section

variable (P : Parameters)

/-- Mathlib's rational point group, including infinity. -/
abbrev Point (a : P.Curve) := (P.curve a).toAffine.Point

/-- One fiber for each abscissa. -/
abbrev Fibers (a : P.Curve) :=
  (x : ZMod P.p) × {y : ZMod P.p // y ^ 2 = x ^ 3 + a.val * x ^ 2 + x}

theorem equation (a : P.Curve) (x y : ZMod P.p) :
    (P.curve a).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a.val * x ^ 2 + x := by
  simp [equation_iff, WeierstrassCurve.toAffine, curve]

/-- Count the extra point at infinity exactly once. -/
def coordinates (a : P.Curve) : P.Point a ≃ Option (P.Fibers a) := by
  letI : (P.curve a).IsElliptic := P.elliptic a
  exact (pointEquiv (P.curve a).toAffine).trans (Equiv.optionCongr
    ((Equiv.subtypeEquivRight fun xy : ZMod P.p × ZMod P.p => P.equation a xy.1 xy.2).trans
      (Equiv.subtypeProdEquivSigmaSubtype
        (fun x y : ZMod P.p => y ^ 2 = x ^ 3 + a.val * x ^ 2 + x))))

theorem group_order (a : P.Curve) : Nat.card (P.Point a) = P.p + 1 := by
  rw [Nat.card_congr (P.coordinates a), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_sigma]
  simp only [Fintype.card_subtype]
  exact congrArg Nat.succ a.property.2

/-- Every public degree admits a cyclic kernel on every admissible curve. -/
theorem generator (a : P.Curve) (i : Fin P.degrees.length) :
    ∃ R : P.Point a, addOrderOf R = P.degrees.get i := by
  let : Finite (P.Point a) := Finite.of_injective _ (P.coordinates a).injective
  let : Fact (P.degrees.get i).Prime := ⟨(P.valid _ (P.degrees.get_mem i)).1⟩
  apply exists_prime_addOrderOf_dvd_card'
  rw [group_order]
  exact P.factor i

/-- Totalized abscissa. Zero at infinity is never used on the kernel list. -/
def abscissa {a : P.Curve} : P.Point a → ZMod P.p
  | .zero => 0
  | .some x _ _ => x

@[simp] theorem abscissa_neg {a : P.Curve} (R : P.Point a) :
    P.abscissa (-R) = P.abscissa R := by
  cases R <;> rfl

theorem zero_double {a : P.Curve} {R : P.Point a} (h : P.abscissa R = 0) :
    2 • R = 0 := by
  rw [two_smul]
  cases R with
  | zero => exact zero_add _
  | some x y ok =>
    change x = 0 at h
    have e := (P.equation a x y).mp ok.1
    have hz : y = 0 := by simpa [h] using e
    have neg : -Point.some x y ok = Point.some x y ok := by
      rw [Point.neg_some]
      simp [negY, WeierstrassCurve.toAffine, curve, hz]
    simpa only [neg] using neg_add_cancel (Point.some x y ok)

/-- Every denominator in the coefficient formula is a unit. -/
theorem abscissa_ne {a : P.Curve} {i : Fin P.degrees.length} {R : P.Point a}
    (h : addOrderOf R = P.degrees.get i) {k : ℕ} (lo : 0 < k) (hi : k < P.degrees.get i) :
    P.abscissa (k • R) ≠ 0 := by
  intro hz
  have he := P.zero_double hz
  rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, h] at he
  obtain ⟨pr, odd⟩ := P.valid _ (P.degrees.get_mem i)
  rcases pr.dvd_mul.mp he with hd | hd
  · have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd
    rw [Nat.odd_iff, e] at odd
    contradiction
  · exact (not_le_of_gt hi) (Nat.le_of_dvd lo hd)

/-- Negating the index leaves the abscissa unchanged. -/
theorem reflected {a : P.Curve} {R : P.Point a} {l k : ℕ}
    (h : addOrderOf R = l) (hk : k ≤ l) :
    P.abscissa ((l - k) • R) = P.abscissa (k • R) := by
  have hl : l • R = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd
  have he : (l - k) • R = -(k • R) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, Nat.sub_add_cancel hk, hl]
  rw [he, abscissa_neg]

end
end CSIDH.Parameters
