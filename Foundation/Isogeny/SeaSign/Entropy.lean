module

public import Foundation.Isogeny.SeaSign.Programming

/-!
# Point mass of SeaSign commitments

Pair the first-coordinate exponents (0,1), (2,3), … in the shifted box.
If the first prime moves the base, at most one endpoint of every pair can
lead to a given curve. The estimate multiplies over independent rounds.
-/

@[expose] public section

namespace SeaSign

open CSIDH Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {G X : Type} [CommGroup G] [MulAction G X] {n w t : Nat}

private def halve (e : Secret (n + 1) w) : Fin (w + 1) × Secret n w :=
  (⟨(e 0).val / 2, by have := (e 0).isLt; omega⟩, fun i => e i.succ)

private theorem neighboring (g : Fin (n + 1) → G) (x : X) (move : g 0 • x ≠ x)
    (e f : Secret (n + 1) w) (tails : ∀ i : Fin n, e i.succ = f i.succ)
    (next : (e 0).val = (f 0).val + 1) :
    classOf g e • x ≠ classOf g f • x := by
  have h : exponent e 0 = exponent f 0 + 1 := by simp [exponent, next]; omega
  have u : classOf g e = classOf g f * g 0 := by
    have same : (fun i : Fin n => g i.succ ^ exponent e i.succ) =
        (fun i : Fin n => g i.succ ^ exponent f i.succ) := by
      funext i
      simp only [exponent, tails]
    simp only [classOf, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      List.prod_cons, h, zpow_add_one, same]
    exact mul_right_comm _ _ _
  rw [u, mul_smul]
  exact fun eq => move (smul_left_cancel _ eq)

private theorem unique (g : Fin (n + 1) → G) (x : X) (move : g 0 • x ≠ x)
    (e f : Secret (n + 1) w) (eq : halve e = halve f)
    (hx : classOf g e • x = classOf g f • x) : e = f := by
  have tail : ∀ i : Fin n, e i.succ = f i.succ := congrFun (congrArg Prod.snd eq)
  have h : (e 0).val / 2 = (f 0).val / 2 := congrArg (fun z => z.1.val) eq
  funext i
  cases i using Fin.cases with
  | zero =>
    have a := mt (neighboring g x move e f tail) (not_not.mpr hx)
    have b := mt (neighboring g x move f e (fun i => (tail i).symm)) (not_not.mpr hx.symm)
    exact Fin.ext (by omega)
  | succ i => exact tail i

private theorem power_div (a b : ℝ≥0∞) (k : Nat) : a ^ k / b ^ k = (a / b) ^ k := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow, mul_pow]

/-- A bound for a full vector of independent commitments. -/
theorem point (g : Fin n → G) (x : X) (i : Fin n) (first : i.val = 0)
    (move : g i • x ≠ x) (w : Nat) (u : Fin t → X) :
    eventProb (uniform (Fin t → Secret n w)) (fun f => (fun j => classOf g (f j) • x) = u) ≤
      (((w + 1 : Nat) : ℝ≥0∞) / ((2 * w + 1 : Nat) : ℝ≥0∞)) ^ t := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have : i = 0 := Fin.ext first
    subst i
    let s : Set (Fin t → Secret (n + 1) w) := {f | (fun j => classOf g (f j) • x) = u}
    let F (f : s) (j : Fin t) := halve (f.val j)
    have inj : Function.Injective F := by
      intro a b h
      apply Subtype.ext
      funext j
      exact unique g x move _ _ (congrFun h j) (congrFun (a.property.trans b.property.symm) j)
    have le := Fintype.card_le_of_injective F inj
    unfold eventProb uniform
    rw [PMF.toOuterMeasure_uniformOfFintype_apply s]
    apply (ENNReal.div_le_div_right (Nat.cast_le.mpr le) _).trans
    simp only [Secret, Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin,
      pow_succ' (2 * w + 1) n, Nat.cast_pow, Nat.cast_mul]
    rw [power_div, ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

/-- The only group action hypothesis in the entropy estimate concerns a
single step on the base curve. -/
def Suite.Moves (P : Suite) : Prop :=
  ∃ i : Fin P.n, i.val = 0 ∧ P.prime i • P.base ≠ P.base

theorem Suite.spread (P : Suite) (move : P.Moves) :
    P.Spread ((((P.wide + 1 : Nat) : ℝ≥0∞) / ((2 * P.wide + 1 : Nat) : ℝ≥0∞)) ^ P.t) := by
  obtain ⟨i, hi, h⟩ := move
  exact fun u => point P.prime P.base i hi h _ u

end
end SeaSign
