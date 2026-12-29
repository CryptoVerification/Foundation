module

public import Foundation.Isogeny.CRS.Ideals
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring

/-!
# Recovering an ordinary curve from its j-invariant

The scaled short model avoids a field division. A nonsquare twist preserves j and
negates the trace. For ordinary traces the sign distinguishes the two possibilities.
-/

@[expose] public section

namespace CRS.Parameters

noncomputable section

variable (P : Parameters)

theorem char : ringChar (ZMod P.p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  have := P.large
  omega

theorem trace_ne : 2 * P.u ≠ 0 := by
  intro h
  exact P.ordinary (h.symm ▸ dvd_zero _)

/-- First short Weierstrass coefficient at twist parameter d. -/
def a (j d : ZMod P.p) := 3 * j * (1728 - j) * d ^ 2

/-- Second short Weierstrass coefficient at twist parameter d. -/
def b (j d : ZMod P.p) := 2 * j * (1728 - j) ^ 2 * d ^ 3

/-- A scaled short model and all of its quadratic twists. -/
def curve (j d : ZMod P.p) : WeierstrassCurve (ZMod P.p) :=
  ⟨0, 0, 0, P.a j d, P.b j d⟩

theorem discriminant (j d : ZMod P.p) :
    (P.curve j d).Δ = -(1728 ^ 2 * j ^ 2 * (1728 - j) ^ 3 * d ^ 6) := by
  simp only [curve, a, b, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem elliptic {j d : ZMod P.p} (h : j ≠ 0) (k : j ≠ 1728) (nz : d ≠ 0) :
    (P.curve j d).IsElliptic := by
  have three : (3 : ZMod P.p) ≠ 0 := by
    have e : ((3 : ℕ) : ZMod P.p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) P.large)
    exact_mod_cast e
  have u : (1728 : ZMod P.p) ≠ 0 := by
    rw [show (1728 : ZMod P.p) = 2 ^ 6 * 3 ^ 3 by ring]
    exact mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero P.char)) (pow_ne_zero _ three)
  constructor
  rw [discriminant, isUnit_iff_ne_zero, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ h))
    (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm k)))) (pow_ne_zero _ nz)

theorem invariant (j d : ZMod P.p) [(P.curve j d).IsElliptic] :
    (P.curve j d).j = j := by
  have c : (P.curve j d).c₄ ^ 3 = (P.curve j d).Δ * j := by
    rw [discriminant]
    simp only [curve, a, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [WeierstrassCurve.j, c, ← WeierstrassCurve.coe_Δ', ← mul_assoc, Units.inv_mul, one_mul]

/-- Number of affine solutions of the short equation. -/
def count (j d : ZMod P.p) :=
  ∑ x : ZMod P.p, (Finset.univ.filter fun y : ZMod P.p =>
    y ^ 2 = x ^ 3 + P.a j d * x + P.b j d).card

/-- The point at infinity cancels the +1 in the trace formula. -/
def trace (j d : ZMod P.p) : ℤ := (P.p : ℤ) - P.count j d

theorem trace_sum (j d : ZMod P.p) :
    P.trace j d =
      -∑ x, quadraticChar (ZMod P.p) (x ^ 3 + P.a j d * x + P.b j d) := by
  have fiber (t : ZMod P.p) :
      (((Finset.univ.filter fun y : ZMod P.p => y ^ 2 = t).card : ℕ) : ℤ) =
      quadraticChar (ZMod P.p) t + 1 := by
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts P.char t
  simp only [trace, count, Nat.cast_sum, fiber, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- A fixed nonsquare chosen once for this prime field. -/
def twist := (quadraticChar_exists_neg_one P.char).choose

theorem twist_char : quadraticChar (ZMod P.p) P.twist = -1 :=
  (quadraticChar_exists_neg_one P.char).choose_spec

theorem twist_ne : P.twist ≠ 0 := by
  intro h
  have ht := P.twist_char
  simp [h] at ht

theorem trace_twist (j : ZMod P.p) : P.trace j P.twist = -P.trace j 1 := by
  rw [trace_sum, trace_sum]
  let χ := quadraticChar (ZMod P.p)
  let t := P.twist
  have scale (x : ZMod P.p) :
      χ ((t * x) ^ 3 + P.a j t * (t * x) + P.b j t) =
        -χ (x ^ 3 + P.a j 1 * x + P.b j 1) := by
    rw [show (t * x) ^ 3 + P.a j t * (t * x) + P.b j t =
      t ^ 3 * (x ^ 3 + P.a j 1 * x + P.b j 1) by unfold a b; ring, map_mul, map_pow]
    rw [show χ t = -1 from P.twist_char]
    ring
  let e := Equiv.mulLeft₀ t P.twist_ne
  rw [← Equiv.sum_comp e (fun x => χ (x ^ 3 + P.a j t * x + P.b j t))]
  change -(∑ x, χ ((t * x) ^ 3 + P.a j t * (t * x) + P.b j t)) = _
  simp_rw [scale, Finset.sum_neg_distrib]
  rfl

/-- Trace admissibility before the endomorphism order check. -/
def Valid (j : ZMod P.p) := j ≠ 0 ∧ j ≠ 1728 ∧
  (P.trace j 1 = 2 * P.u ∨ P.trace j 1 = -(2 * P.u))

/-- Algorithm 9, lines 1–3. -/
def select (j : ZMod P.p) := if P.trace j 1 = 2 * P.u then 1 else P.twist

theorem select_ne (j : ZMod P.p) : P.select j ≠ 0 := by
  unfold select
  split
  · exact one_ne_zero
  · exact P.twist_ne

theorem selected {j : ZMod P.p} (h : P.Valid j) : P.trace j (P.select j) = 2 * P.u := by
  unfold select
  split
  · assumption
  next ne => rw [trace_twist, h.2.2.resolve_left ne, neg_neg]

theorem unique {j : ZMod P.p} (h : P.Valid j) (d : ZMod P.p)
    (hd : d = 1 ∨ d = P.twist) : P.trace j d = 2 * P.u ↔ d = P.select j := by
  constructor
  · intro he
    rcases hd with rfl | rfl
    · simp [select, he]
    rw [trace_twist] at he
    have hn : P.trace j 1 ≠ 2 * P.u := by have := P.trace_ne; omega
    simp [select, hn]
  · rintro rfl
    exact P.selected h

end
end CRS.Parameters
