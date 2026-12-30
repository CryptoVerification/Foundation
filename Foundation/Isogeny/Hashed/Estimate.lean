module

public import Foundation.QROM.Hiding
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# From query weight to indistinguishability

A positive integer controls the tradeoff between the inverse-polynomial
term and the coefficient of query exposure. The same estimate is preserved
by averaging, including over secret keys and private oracle tables.
-/

@[expose] public section

namespace Isogeny.Hashed

open FiatShamir QROM Filter
open scoped ENNReal
noncomputable section

/-- The maximal one-sided distinguishing gap. -/
def gap (a b : Bool → ℝ≥0∞) := (a true - b true) ⊔ (b true - a true)

/-- A two-outcome comparison with an unnormalized expected query count. -/
structure Estimate (q : Nat) (a b : Bool → ℝ≥0∞) (w : ℝ≥0∞) : Prop where
  /-- The real experiment always outputs a bit. -/
  real : a true + a false = 1
  /-- The ideal experiment always outputs a bit. -/
  ideal : b true + b false = 1
  /-- Weighted comparison in the same direction for either output. -/
  compare : ∀ d (m : Nat), 0 < m →
    m * a d ≤ ((m + 2 * q : Nat) : ℝ≥0∞) * (b d + m * (w + w))

namespace Estimate

variable {q : Nat} {a b : Bool → ℝ≥0∞} {w : ℝ≥0∞}

theorem average {X : Type} (μ : PMF X) {f g : X → Bool → ℝ≥0∞} {v : X → ℝ≥0∞}
    (h : ∀ x, Estimate q (f x) (g x) (v x)) :
    Estimate q (fun d => mean μ (fun x => f x d)) (fun d => mean μ (fun x => g x d))
      (mean μ v) where
  real := by simp only [← mean_add, fun x => (h x).real, mean_const]
  ideal := by simp only [← mean_add, fun x => (h x).ideal, mean_const]
  compare d m hm := by
    simp only [← mean_add, scale]
    exact mean_mono μ fun x => (h x).compare d m hm

theorem mono (h : Estimate q a b w) {v : ℝ≥0∞} (le : w ≤ v) :
    Estimate q a b v :=
  { h with compare := fun d m hm => (h.compare d m hm).trans (by gcongr) }

private theorem point (h : Estimate q a b w) (d : Bool) (m : Nat) (hm : 0 < m)
    (ε : ℝ≥0∞) (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    a d ≤ b d + (ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w)) := by
  have hb : b d ≤ 1 := by
    rw [← h.ideal]
    cases d <;> simp
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hm.ne')
    (ENNReal.natCast_ne_top m)).mp
  apply (h.compare d m hm).trans
  rw [mul_add, mul_add (m : ℝ≥0∞) (b d), mul_add (m : ℝ≥0∞) ε,
    mul_left_comm _ (m : ℝ≥0∞) (w + w), ← add_assoc]
  apply add_le_add_left
  rw [Nat.cast_add, add_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right' hb).trans small)

/-- Finite bound at any chosen positive integer weight. -/
theorem bound (h : Estimate q a b w) (m : Nat) (hm : 0 < m)
    (ε : ℝ≥0∞) (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    gap a b ≤ ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  refine sup_le (tsub_le_iff_right.mpr ((h.point true m hm ε small).trans_eq
    (add_comm _ _))) ?_
  have fin : b false ≠ ∞ := by
    have hb : b false ≤ 1 := by rw [← h.ideal]; simp
    exact ne_of_lt (hb.trans_lt ENNReal.one_lt_top)
  apply tsub_le_iff_right.mpr
  apply (ENNReal.add_le_add_iff_left fin).mp
  rw [add_comm (b false) (b true), h.ideal, ← h.real]
  exact (add_le_add le_rfl (h.point false m hm ε small)).trans_eq (by ac_rfl)

end Estimate

/-- Polynomially many queries preserve negligibility of the distinguishing gap
whenever the total query weight on the hidden addresses is negligible. -/
theorem secure {q : Nat → Nat} {a b : Nat → Bool → ℝ≥0∞} {w : Nat → ℝ≥0∞}
    (game : ∀ n, Estimate (q n) (a n) (b n) (w n))
    (poly : PolynomiallyBounded q) (rare : Negligible w) :
    Negligible (fun n => gap (a n) (b n)) := by
  intro k
  let m := fun n => (2 * q n + 1) * (n + 1) ^ (k + 2)
  have pq := (PolynomiallyBounded.const 2).mul poly
  have pm : PolynomiallyBounded m :=
    (pq.add (.const 1)).mul ((PolynomiallyBounded.id.add (.const 1)).pow _)
  filter_upwards [((rare.add rare).mul_polynomial (pm.add pq)) (k + 1),
    eventually_ge_atTop 1] with n hn hn1
  have pos : 0 < m n := by unfold m; positivity
  have small : ((2 * q n : Nat) : ℝ≥0∞) ≤ (m n : ℝ≥0∞) * invPoly (k + 2) n := by
    unfold m invPoly
    rw [Nat.cast_mul (2 * q n + 1), Nat.cast_pow, mul_assoc, ENNReal.mul_inv_cancel (by positivity)
      (ENNReal.pow_ne_top (by simp)), mul_one]
    exact_mod_cast Nat.le_succ _
  apply ((game n).bound _ pos _ small).trans
  apply (add_le_add le_rfl hn).trans
  let t : ℝ≥0∞ := ((n + 1 : Nat) : ℝ≥0∞)
  have ht : 2 ≤ t := by unfold t; exact_mod_cast Nat.succ_le_succ hn1
  change (t ^ (k + 2))⁻¹ + (t ^ (k + 2))⁻¹ ≤ (t ^ (k + 1))⁻¹
  rw [← two_mul]
  apply (mul_le_mul_left ht _).trans
  rw [pow_succ _ (k + 1), mul_comm (t ^ _), ENNReal.mul_inv (by simp [t]) (by simp [t]),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp [t]) (by simp [t]), one_mul]

end
end Isogeny.Hashed
