module

public import Foundation.Isogeny.SeaSign.Security
public import Foundation.Isogeny.SeaSign.Entropy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# SeaSign family theorem with derived commitment entropy

A single nontrivial prime step suffices. The proof does not postulate any
distributional mixing of products of ideal classes.
-/

@[expose] public section

namespace SeaSign

open Foundation.Probability Filter
open scoped ENNReal

private theorem geometric {t : Nat → Nat} (large : ∀ᶠ n in atTop, n ≤ t n) :
    Negligible (fun n => (2 / 3 : ℝ≥0∞) ^ t n) := by
  intro k
  let r : ℝ := 3 / 2
  have hr : 1 < r := by norm_num [r]
  have hp : 0 < r := by linarith
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (k + 1) hr).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / r by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [large, eventually_ge_atTop N] with n hn hn'
  have e : (((n + 1 : Nat) : ℝ) ^ (k + 1)) / r ^ (n + 1) < 1 / r :=
    hN (n + 1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) hp, pow_succ r, one_mul] at e
  have m := (lt_of_mul_lt_mul_right e hp.le).le.trans (pow_le_pow_right₀ hr.le hn)
  rw [invPoly, ← ENNReal.inv_le_inv, inv_inv, ENNReal.inv_pow,
    ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_pow, ENNReal.toReal_natCast]
  simpa [r, ENNReal.toReal_div] using m

private theorem ratio {w : Nat} (pos : 0 < w) :
    ((w + 1 : Nat) : ℝ≥0∞) / ((2 * w + 1 : Nat) : ℝ≥0∞) ≤ 2 / 3 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (1 : ℝ) ≤ w := by exact_mod_cast pos
  linarith

private theorem root {f : Nat → ℝ≥0∞} (small : Negligible fun n => f n ^ 2) :
    Negligible f := by
  intro k
  filter_upwards [small (k + k + 1)] with n h
  rw [invPoly, show k + k + 1 + 1 = (k + 1) * 2 by omega, pow_mul, ENNReal.inv_pow] at h
  exact (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp h

variable (P : Nat → Suite) {M : Nat → Type}

/-- Problem 2 on keys from the actual secret box, for the supplied class. -/
def Hard (allowed : (∀ n, (P n).Solver) → Prop) : Prop :=
  ∀ B, allowed B → Negligible (fun n => (P n).advantage (B n))

/-- Classical ROM EUF-CMA with polynomially many signature attempts and
hash queries. The class membership of the derived solver is explicit. -/
theorem secure (A : ∀ n, (P n).Curve → (P n).Attack (M n)) {h q : Nat → Nat}
    (hash : PolynomiallyBounded h) (sign : PolynomiallyBounded q)
    (budget : ∀ n x, (P n).Bounded (A n x) (h n) (q n))
    (move : ∀ n, (P n).Moves) (positive : ∀ n, 0 < (P n).B)
    (rounds : ∀ᶠ n in atTop, n ≤ (P n).t)
    {allowed : (∀ n, (P n).Solver) → Prop} (hard : Hard P allowed)
    (closed : allowed (fun n => (P n).reduction (A n) (h n) (q n))) :
    Negligible (fun n => winProb ((P n).game (A n))) := by
  have rate := geometric rounds
  have challenge : Negligible (fun n => ((2 ^ (P n).t : Nat) : ℝ≥0∞)⁻¹) := by
    refine Negligible.mono ?_ rate
    intro n
    rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
    have half : (2 : ℝ≥0∞)⁻¹ ≤ 2 / 3 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      norm_num [ENNReal.toReal_div]
    exact pow_le_pow_left₀ zero_le half _
  have entropy : Negligible (fun n =>
      ((((P n).wide + 1 : Nat) : ℝ≥0∞) / ((2 * (P n).wide + 1 : Nat) : ℝ≥0∞)) ^ (P n).t) := by
    refine Negligible.mono ?_ rate
    intro n
    have pos : 0 < (P n).wide := Nat.add_pos_right _ (positive n)
    exact pow_le_pow_left₀ zero_le (ratio pos) _
  have imp := root (Negligible.mono (fun n => (P n).square (A n) (h n) (q n))
    ((hard _ closed).add challenge))
  have first := imp.mul_polynomial (hash.add (PolynomiallyBounded.const 1))
  have second := (entropy.mul_polynomial (hash.add sign)).mul_polynomial sign
  exact Negligible.mono (fun n => (P n).transfer (A n) (h n) (q n) (budget n)
    ((P n).spread (move n))) (first.add second)

end SeaSign
