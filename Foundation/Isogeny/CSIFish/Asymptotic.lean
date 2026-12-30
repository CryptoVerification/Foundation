module

public import Foundation.Isogeny.CSIFish.Security
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic security of CSI-FiSh families

The two numerical hypotheses concern cardinalities. They allow the alphabet,
number of rounds and group size to vary independently with the parameter.
-/

@[expose] public section

namespace CSIFish

open Foundation.Probability Filter
open scoped ENNReal

/-- An exponential lower bound on the support makes guessing negligible. -/
theorem guessing {size : Nat → Nat} (growth : ∀ᶠ n in atTop, 2 ^ n ≤ size n) :
    Negligible (fun n => (size n : ℝ≥0∞)⁻¹) := by
  intro k
  have small := (tendsto_pow_const_div_const_pow_of_one_lt (k + 1)
    (r := 2) (by norm_num)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 small
  filter_upwards [growth, eventually_ge_atTop N] with n hn hn'
  have h : (((n + 1 : Nat) : ℝ) ^ (k + 1)) / 2 ^ (n + 1) < 1 / 2 :=
    hN (n + 1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), pow_succ (2 : ℝ), one_mul] at h
  have b : (n + 1) ^ (k + 1) ≤ (2 : Nat) ^ n := by
    exact_mod_cast (lt_of_mul_lt_mul_right h (by norm_num)).le
  rw [invPoly, ENNReal.inv_le_inv]
  exact_mod_cast b.trans hn

private theorem square_root {f : Nat → ℝ≥0∞} (small : Negligible fun n => f n ^ 2) :
    Negligible f := by
  intro k
  filter_upwards [small (k + k + 1)] with n h
  rw [invPoly, show k + k + 1 + 1 = (k + 1) * 2 by omega, pow_mul, ENNReal.inv_pow] at h
  exact (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp h

variable (P : Nat → Suite) {M : Nat → Type}

/-- Twisted MT-GAIP hardness is parameterized by the computational class,
independently of the signature game. -/
def Hard (allowed : (∀ n, (P n).Solver) → Prop) : Prop :=
  ∀ B, allowed B → Negligible (fun n => (P n).advantage (B n))

/-- EUF-CMA for any family with polynomially many queries whose derived
relation solver belongs to the computational class in the hardness assumption. -/
theorem secure (A : ∀ n, (P n).Key → (P n).Attack (M n)) {h q : Nat → Nat}
    (hash : PolynomiallyBounded h) (sign : PolynomiallyBounded q)
    (budget : ∀ n x, (P n).Bounded (A n x) (h n) (q n))
    (challenge : ∀ᶠ n in atTop, 2 ^ n ≤ ((P n).keys * 2 + 1) ^ (P n).rounds)
    (entropy : ∀ᶠ n in atTop, 2 ^ n ≤ Fintype.card (P n).G ^ (P n).rounds)
    {allowed : (∀ n, (P n).Solver) → Prop} (hard : Hard P allowed)
    (closed : allowed (fun n => (P n).reduction (A n) (h n) (q n))) :
    Negligible (fun n => winProb ((P n).game (A n))) := by
  have imp := square_root (Negligible.mono
    (fun n => (P n).square (A n) (h n) (q n)) ((hard _ closed).add (guessing challenge)))
  have first := imp.mul_polynomial (hash.add (PolynomiallyBounded.const 1))
  have second := ((guessing entropy).mul_polynomial (hash.add sign)).mul_polynomial sign
  exact Negligible.mono (fun n => (P n).forgery (A n) (h n) (q n) (budget n))
    (first.add second)

end CSIFish
