module

public import Foundation.Isogeny.CTIDH.Schedule

/-!
# Equalization of CTIDH batch success probabilities

We model the ideal natural-success law and an independent exactly uniform
threshold draw. The 256-bit modular implementation is outside this model.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

namespace CTIDH.Coin
noncomputable section

/-- Exactly uniform integer draw below d, tested against threshold k. -/
def threshold (k d : ℕ) [NeZero d] : PMF Bool :=
  (uniform (Fin d)).map fun i => decide (i.val < k)

theorem threshold_mass {k d : ℕ} [NeZero d] (h : k ≤ d) :
    threshold k d true = (k : ℝ≥0∞) / d := by
  classical
  have hc : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
    rcases h.eq_or_lt with rfl | hk
    · simp
    · have eq : (Finset.univ.filter (fun i : Fin d => i.val < k)) =
          Finset.Iio (⟨k, hk⟩ : Fin d) := by
        ext i
        simp [Fin.lt_def]
      rw [eq, Fin.card_Iio]
  rw [threshold, PMF.map_apply, tsum_fintype]
  simp only [uniform, PMF.uniformOfFintype_apply, Fintype.card_fin,
    eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter _ (fun _ => (d : ℝ≥0∞)⁻¹), Finset.sum_const, hc, nsmul_eq_mul,
    div_eq_mul_inv]

theorem ext_true {p q : PMF Bool} (h : p true = q true) : p = q := by
  have total (u : PMF Bool) : u true + u false = 1 := by
    simpa [tsum_fintype, Fintype.sum_bool] using u.tsum_coe
  apply PMF.ext
  intro b
  cases b
  · apply (ENNReal.add_right_inj (PMF.apply_ne_top p true)).mp
    rw [total p, h, total q]
  · exact h

/-- A natural failure never spends budget. A natural success also needs
the independent artificial flag. -/
def both (p q : PMF Bool) : PMF Bool :=
  p.bind fun b => if b then q else PMF.pure false

theorem both_true (p q : PMF Bool) : both p q true = p true * q true := by
  simp [both, PMF.bind_apply, tsum_fintype, PMF.pure_apply]

theorem threshold_bound {p l : ℕ} (hl : p ≤ l) :
    l * (p - 1) ≤ p * (l - 1) := by
  rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one, mul_comm l p]
  exact Nat.sub_le_sub_left hl _

/-- The public minimum p determines the output law for any chosen prime l. -/
theorem equalized {p l : ℕ} [NeZero p] [NeZero (p * (l - 1))]
    (hp : 1 < p) (hl : p ≤ l) (natural : PMF Bool)
    (law : natural true = ((l - 1 : ℕ) : ℝ≥0∞) / l) :
    both natural (threshold (l * (p - 1)) (p * (l - 1))) = threshold (p - 1) p := by
  apply ext_true
  rw [both_true, law, threshold_mass (threshold_bound hl),
    threshold_mass (Nat.sub_le _ _), ← ENNReal.mul_div_mul_comm
      (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    Nat.cast_mul, Nat.cast_mul]
  have hc : (l : ℝ≥0∞) * ((l - 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show l ≠ 0 by omega))
      (by exact_mod_cast (show l - 1 ≠ 0 by omega))
  have ht : (l : ℝ≥0∞) * ((l - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by
    rw [← Nat.cast_mul]
    exact ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_div_mul_left (((p - 1 : ℕ) : ℝ≥0∞)) (p : ℝ≥0∞) hc ht]
  congr 1
  · rw [← mul_assoc, mul_comm _ (l : ℝ≥0∞)]
  · rw [mul_comm (p : ℝ≥0∞), ← mul_assoc]

end
end CTIDH.Coin
