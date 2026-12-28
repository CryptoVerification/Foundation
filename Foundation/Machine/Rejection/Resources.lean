module

public import Foundation.Crypto.Semantics.Asymptotic.AdvantageBound
public import Foundation.Machine.BoundedRejectionSemantics
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial resource bounds for rejection sampling

Polynomial upper bounds on the physical unary counter and the input
width pay for execution. A separate lower bound on the number of trials
makes the geometric error negligible.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling
open Filter
open scoped ENNReal

theorem input_polynomial {q r : Nat → Nat}
    (hw : PolynomiallyBounded (fun n => (q n).bits.length))
    (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => (input (r n) (q n).bits).length) := by
  simp only [input_length]
  exact (hr.add hw).add (PolynomiallyBounded.const 1)

theorem budget_profile {size : Nat → Nat} (h : PolynomiallyBounded size) :
    PolynomiallyBounded (fun n => budget (size n)) := by
  have a := ((PolynomiallyBounded.const 16).mul h).add (PolynomiallyBounded.const 16)
  exact a.add (h.mul a)

theorem time_polynomial {q r : Nat → Nat}
    (hw : PolynomiallyBounded (fun n => (q n).bits.length))
    (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => budget (input (r n) (q n).bits).length) :=
  budget_profile (input_polynomial hw hr)

theorem space_polynomial {q r : Nat → Nat}
    (hw : PolynomiallyBounded (fun n => (q n).bits.length))
    (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => storage (input (r n) (q n).bits).length) :=
  StructuredCodeEncoding.bound_polynomial program PolynomiallyBounded.zero
    ((input_polynomial hw hr).add (PolynomiallyBounded.const 2)) (time_polynomial hw hr)

noncomputable def error (r : Nat → Nat) (n : Nat) : ℝ≥0∞ := (1/2 : ℝ≥0∞) ^ (r n)

theorem linear_negligible : Negligible (error (fun n => n + 1)) := by
  intro k
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN (n + 1) (by omega)
  have hr : ((n + 1 : Nat) : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (n + 1) :=
    ((div_lt_one (by positivity)).mp h).le
  have hn' : (n + 1) ^ (k + 1) ≤ 2 ^ (n + 1) := by exact_mod_cast hr
  unfold error invPoly
  rw [one_div, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
  exact_mod_cast hn'

theorem error_negligible {r : Nat → Nat} (hr : ∀ᶠ n in atTop, n + 1 ≤ r n) :
    Negligible (error r) := by
  apply Negligible.mono_eventually _ linear_negligible
  filter_upwards [hr] with n hn
  exact pow_le_pow_right_of_le_one' (by norm_num : (1/2 : ℝ≥0∞) ≤ 1) hn

theorem repeated_negligible {calls r : Nat → Nat} (hc : PolynomiallyBounded calls)
    (hr : ∀ᶠ n in atTop, n + 1 ≤ r n) :
    Negligible (fun n => (calls n : ℝ≥0∞) * error r n) :=
  Negligible.mul_polynomial (error_negligible hr) hc

theorem linear_resources {q : Nat → Nat}
    (hw : PolynomiallyBounded (fun n => (q n).bits.length)) :
    PolynomiallyBounded (fun n => budget (input (n + 1) (q n).bits).length) ∧
    PolynomiallyBounded (fun n => storage (input (n + 1) (q n).bits).length) ∧
    Negligible (error (fun n => n + 1)) := by
  have h := PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  exact ⟨time_polynomial hw h, space_polynomial hw h, linear_negligible⟩

end Machine.BoundedRejectionSampling
