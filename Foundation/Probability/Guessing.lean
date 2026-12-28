module

public import Foundation.Probability.Boolean
public import Foundation.Probability.Secrecy

/-!
# Binary guessing in the Markov category

For a channel from the challenge bit to a Boolean guess, twice the guessing advantage is the
gap between the two probabilities of answering true. It vanishes exactly when the channel
factors through discard.
-/

@[expose] public section

namespace Foundation.Probability

open CategoryTheory
open scoped ENNReal

namespace Stoch

/-- Sample a fair input and test whether the channel guesses it correctly. -/
noncomputable def guessGame (g : of Bool ⟶ of Bool) : PMF Bool :=
  sampleBit.bind fun b => (g b).bind fun y => PMF.pure (y == b)

variable (g : of Bool ⟶ of Bool)

/-- Twice the winning probability is the sum of the two diagonal entries. -/
theorem two_mul_winProb : 2 * winProb (guessGame g) = g true true + g false false := by
  simp [winProb_eq, guessGame, PMF.bind_apply, sampleBit, uniform, tsum_fintype]
  rw [← mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

private theorem bool_sum (p : PMF Bool) : p true + p false = 1 := by
  simpa [tsum_fintype] using p.tsum_coe

private theorem bool_ext {p q : PMF Bool} (h : p true = q true) : p = q := by
  have both := (bool_sum p).trans (bool_sum q).symm
  rw [h] at both
  apply PMF.ext
  intro b
  cases b
  · exact (ENNReal.add_right_inj (q.apply_ne_top true)).mp both
  · exact h

/-- Conversion between guessing and distinguishing normalizations. -/
theorem two_mul_guessingAdvantage :
    2 * guessingAdvantage (winProb (guessGame g)) =
      probabilityGap (g true true) (g false true) := by
  have h₂ : (2 : ℝ≥0∞) ≠ ∞ := by simp
  rw [guessingAdvantage, probabilityGap, mul_max_of_nonneg _ _ zero_le,
    ENNReal.mul_sub (fun _ _ => h₂), ENNReal.mul_sub (fun _ _ => h₂),
    two_mul_winProb, ENNReal.mul_div_cancel (by simp) h₂, ← bool_sum (g false),
    ENNReal.add_sub_add_eq_sub_right ((g false).apply_ne_top false),
    ENNReal.add_sub_add_eq_sub_right ((g false).apply_ne_top false)]
  rfl

/-- The normalized guessing advantage is always at most one half. -/
theorem guessingAdvantage_le_half : guessingAdvantage (winProb (guessGame g)) ≤ 1 / 2 := by
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  rw [two_mul_guessingAdvantage, ENNReal.mul_div_cancel (by simp) (by simp)]
  simpa only [winProb_eq] using winProb_gap_le_one (g true) (g false)

/-- Exact guessing security is input independence in the discrete Markov category. -/
theorem guessingAdvantage_eq_zero_iff :
    guessingAdvantage (winProb (guessGame g)) = 0 ↔ InputIndependent g := by
  have twice (p : ℝ≥0∞) : 2 * p = 0 ↔ p = 0 := by simp
  rw [← twice, two_mul_guessingAdvantage, probabilityGap.eq_zero_iff]
  constructor
  · intro h
    refine (InputIndependent.stoch_iff g).mpr ⟨g false, ?_⟩
    intro b
    cases b
    · rfl
    · exact bool_ext h
  · intro h
    exact congrArg (fun p : PMF Bool => p true) (h.equal_laws true false)

end Stoch

end Foundation.Probability
