module

public import Foundation.SQIsign.Mixing
public import Foundation.SQIsign.Machine
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quantitative classical ROM bounds for the SQIsign signature format
-/

@[expose] public section

namespace SQIsign

open FiatShamir Foundation.Probability Filter
open scoped ENNReal
noncomputable section

/-- A challenge length at least the security parameter gives a negligible
equal-challenge probability, independently of the isogeny backend. -/
theorem challenge_negligible (S : Nat → Suite)
    (bits : ∀ᶠ n in atTop, n ≤ (S n).params.bits) :
    Negligible (fun n => (S n).protocol.knowledgeError) := by
  intro k
  have small := (tendsto_pow_const_div_const_pow_of_one_lt (k + 1)
    (r := 2) (by norm_num)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 small
  filter_upwards [bits, eventually_ge_atTop N] with n hn hn'
  have h : (((n + 1 : Nat) : ℝ) ^ (k + 1)) / 2 ^ (n + 1) < 1 / 2 :=
    hN (n + 1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), pow_succ (2 : ℝ), one_mul] at h
  have b : (n + 1) ^ (k + 1) ≤ (2 : Nat) ^ n := by
    exact_mod_cast (lt_of_mul_lt_mul_right h (by norm_num)).le
  rw [Suite.knowledgeError, invPoly, ENNReal.inv_le_inv]
  exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide) hn)

variable {S : Suite} {M : Type} (G : Geometry S)

/-- Only elementary commitment estimates and the two computational assumptions
remain in the concrete bound. Here β bounds the residual simulation discrepancy
before switching the curve distribution, and η² covers the relation and challenge. -/
theorem Geometry.bound (two : G.TwoOpenings) (body : S.Key → G.Hint → PMF S.Body)
    (μ : PMF S.Curve) (A : S.Key → S.Attack M) (h q : Nat)
    {ρ δ β η : ℝ≥0∞}
    (law : ∀ k ∈ S.keygen.support, (S.commit k.1 k.2).map Prod.fst = μ)
    (mass : ∀ a, eventProb G.stationary (· = a) ≤ ρ)
    (mixing : Close μ G.stationary δ)
    (budget : ∀ x, S.protocol.Bounded (S.expand x (A x)) h q)
    (privacy : S.protocol.gap (G.hints μ) (G.simulator body) q
      (S.protocol.observer (fun x => S.expand x (A x)) h) ≤ β)
    (oneEnd : S.protocol.relationAdv G.OneEnd G.hsim q
        (S.protocol.solver (G.sound two) (G.simulator body) (fun x => S.expand x (A x)) h) +
      ((2 ^ S.params.bits : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (S.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * (β + q * δ + η) +
      q * (((h + q : Nat) : ℝ≥0∞) * (ρ + δ)) := by
  rw [S.game_eq]
  rw [← S.knowledgeError] at oneEnd
  exact S.protocol.bound (G.sound two) G.hsim (G.simulator body) _ h q budget
    (G.spread μ mixing law mass)
    ((G.gap μ mixing _ q _).trans (add_le_add privacy le_rfl)) oneEnd

end
end SQIsign
