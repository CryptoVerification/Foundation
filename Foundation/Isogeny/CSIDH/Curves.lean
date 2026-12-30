module

public import Foundation.Isogeny.CSIDH.Parameters
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Montgomery coefficients over the public prime field

The decoder tests nonsingularity and the full point count. This is a reference
decision procedure, independent of the randomized test in the implementation.
The starting coefficient has trace zero by cancellation of the quadratic character.
-/

@[expose] public section

namespace CSIDH.Parameters

variable (P : Parameters)

instance : Fact P.p.Prime := ⟨P.prime⟩

theorem residue : P.p % 4 = 3 := by
  have := P.factors
  omega

theorem char : ringChar (ZMod P.p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  have := P.residue
  omega

/-- Count all solutions (x,y) of the affine Montgomery equation. -/
def count (a : ZMod P.p) : ℕ :=
  ∑ x : ZMod P.p, (Finset.univ.filter fun y : ZMod P.p =>
    y ^ 2 = x ^ 3 + a * x ^ 2 + x).card

private theorem trace (a : ZMod P.p) :
    (P.count a : ℤ) = (∑ x, quadraticChar (ZMod P.p) (x ^ 3 + a * x ^ 2 + x)) + P.p := by
  have fiber (t : ZMod P.p) :
      (((Finset.univ.filter fun y : ZMod P.p => y ^ 2 = t).card : ℕ) : ℤ) =
      quadraticChar (ZMod P.p) t + 1 := by
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts P.char t
  simp only [count, Nat.cast_sum, fiber, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-- The two fibers above x on the curve and −x on the twist give two points on average. -/
theorem count_twist (a : ZMod P.p) : P.count a + P.count (-a) = 2 * P.p := by
  have minus : quadraticChar (ZMod P.p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr P.residue
  let f (b x : ZMod P.p) := quadraticChar (ZMod P.p) (x ^ 3 + b * x ^ 2 + x)
  have odd (x : ZMod P.p) : f (-a) (-x) = -f a x := by
    unfold f
    rw [show (-x) ^ 3 + -a * (-x) ^ 2 + -x = -1 * (x ^ 3 + a * x ^ 2 + x) by ring,
      map_mul, minus, neg_one_mul]
  have h := Equiv.sum_comp (Equiv.neg (ZMod P.p)) (f (-a))
  simp only [Equiv.neg_apply, odd, Finset.sum_neg_distrib] at h
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, trace, trace, Nat.cast_mul, Nat.cast_ofNat]
  change (∑ x, f a x) + P.p + ((∑ x, f (-a) x) + P.p) = _
  omega

theorem count_zero : P.count 0 = P.p := by
  have h := P.count_twist 0
  rw [neg_zero] at h
  omega

/-- Nonsingular coefficient with p affine points and one point at infinity. -/
def Valid (a : ZMod P.p) := a ^ 2 ≠ 4 ∧ P.count a = P.p

instance (a : ZMod P.p) : Decidable (P.Valid a) := by unfold Valid; infer_instance

/-- Valid peer public keys. -/
abbrev Curve := {a : ZMod P.p // P.Valid a}

/-- The starting curve y² = x³ + x has coefficient zero. -/
def base : P.Curve := ⟨0, by
  have h : (4 : ZMod P.p) ≠ 0 := by
    rw [show (4 : ZMod P.p) = 2 ^ 2 by ring]
    exact pow_ne_zero _ (Ring.two_ne_zero P.char)
  exact ⟨by rw [zero_pow (by decide : 2 ≠ 0)]; exact Ne.symm h, P.count_zero⟩⟩

instance : Nonempty P.Curve := ⟨P.base⟩

/-- The quadratic twist in Montgomery form when −1 is a nonsquare. -/
def twist (a : P.Curve) : P.Curve :=
  ⟨-a.val, by
    obtain ⟨h, k⟩ := a.property
    have t := P.count_twist a.val
    exact ⟨by rwa [neg_sq], by omega⟩⟩

@[simp] theorem twist_val (a : P.Curve) : (P.twist a).val = -a.val := rfl

@[simp] theorem twist_twice (a : P.Curve) : P.twist (P.twist a) = a := by
  ext
  simp

@[simp] theorem twist_base : P.twist P.base = P.base := by
  ext
  simp [base]

/-- Uncompressed coefficient codec with exhaustive validation. -/
def codec : Codec P.Curve (ZMod P.p) where
  encode := Subtype.val
  decode := fun a => if h : P.Valid a then some ⟨a, h⟩ else none
  complete := fun x => by simp [x.property]
  sound := by
    intro a x h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h).symm
    · contradiction

/-- Weierstrass model of a decoded coefficient. -/
def curve (x : P.Curve) : WeierstrassCurve (ZMod P.p) := ⟨0, x.val, 0, 1, 0⟩

theorem discriminant (x : P.Curve) : (P.curve x).Δ = 2 ^ 4 * (x.val ^ 2 - 4) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem elliptic (x : P.Curve) : (P.curve x).IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero P.char)) (sub_ne_zero.mpr x.property.1)

/-- Decoding accepts exactly the intended coefficients. -/
theorem accepts (a : ZMod P.p) :
    P.codec.decode a ≠ none ↔ a ^ 2 ≠ 4 ∧ P.count a + 1 = P.p + 1 := by
  by_cases h : P.Valid a
  · simp [codec, h]; exact h
  · simp [codec, h]
    exact fun n e => h ⟨n, e⟩

end CSIDH.Parameters
