module

public import Foundation.QROM.Quadratic

/-!
# One-point measure and reprogram

The measured branch is evaluated once with the original oracle at the cut
and once with its updated value. The two continuations are alternatives in
a sum over positions, never two evaluations of a copied quantum state.
-/

@[expose] public section

namespace QROM.Program

open FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]

/-- Pathwise coherent query budget, independent of local gates. -/
def Queries : Program I b W M Sig → Nat → Prop
  | .submit .., _ => True
  | .gate _ k, q => Queries k q
  | .query k, q => 0 < q ∧ Queries k (q - 1)
  | @measure _ _ _ _ _ _ _ Y _ _ k, q => ∀ y : Y, Queries (k y) q
  | .draw _ k, q => ∀ y, Queries (k y) q
  | .sign _ k, q => ∀ σ, Queries (k σ) q

/-- Query number and before/after choice, plus the final submission. -/
def slots (q : Nat) := 2 * q + 1

theorem slots_pos (q : Nat) : 0 < slots q := Nat.succ_pos _

variable (H : I → BitVec b) (i : I) (c : BitVec b)
    (signer : M → PMF Sig) (verify : M → Sig → Bool)

/-- Sum of the winning weights for one fixed measured input i and external
challenge c. Positions past an early submission contribute zero. -/
def cuts : Program I b W M Sig → List M → (Basis I b W → ℂ) → ℝ≥0∞
  | .submit m σ, log, ψ => score H signer verify (.submit m σ) log ψ
  | .gate g k, log, ψ => cuts k log (g.act ψ)
  | .query k, log, ψ =>
    let H' := Function.update H i c
    let P := project Prod.fst i ψ
    cuts k log ((oracle H).act ψ) +
      (score H' signer verify k log ((oracle H').act P) +
       score H' signer verify k log ((oracle H).act P))
  | @measure _ _ _ _ _ _ _ Y _ label k, log, ψ =>
    ∑ y : Y, cuts (k y) log (project label y ψ)
  | .draw μ k, log, ψ => mean μ fun y => cuts (k y) log ψ
  | .sign m k, log, ψ => mean (signer m) fun σ => cuts (k σ) (m :: log) ψ

private theorem difference (ψ : Basis I b W → ℂ) :
    let P := project Prod.fst i ψ
    let H' := Function.update H i c
    (oracle H').act ψ =
      (oracle H).act ψ + (oracle H').act P - (oracle H).act P := by
  funext z
  change ψ (xor (Function.update H i c) z) =
    ψ (xor H z) + project Prod.fst i ψ (xor (Function.update H i c) z) -
      project Prod.fst i ψ (xor H z)
  by_cases h : z.1 = i
  · simp [project, xor, h, add_comm]
  · simp [project, xor, h]

private theorem combine {a d x y z : ℝ≥0∞} {n : Nat} (hn : 0 < n)
    (h : n * d ≤ (n + 2 : ℝ≥0∞) * (a + n * (x + y))) (ha : a ≤ n * z) :
    d ≤ (n + 2 : ℝ≥0∞) * (z + (x + y)) := by
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hn.ne')
    (ENNReal.natCast_ne_top n)).mp
  apply h.trans
  rw [mul_left_comm (n : ℝ≥0∞) (n + 2), mul_add (n : ℝ≥0∞) z]
  exact mul_le_mul_right (add_le_add ha le_rfl) _

/-- Pointwise measure-and-reprogram inequality, also after any classical history. -/
theorem reprogram (p : Program I b W M Sig) (q : Nat) (hq : p.Queries q)
    (log : List M) (ψ : Basis I b W → ℂ) :
    score (Function.update H i c) signer verify p log ψ ≤
      slots q * cuts H i c signer verify p log ψ := by
  induction p generalizing q log ψ with
  | submit =>
    simp only [score, cuts]
    exact le_mul_of_one_le_left' (by exact_mod_cast slots_pos q)
  | gate g k ih => exact ih _ hq _ _
  | query k ih =>
    rw [Queries] at hq
    cases q with
    | zero => omega
    | succ q =>
      rw [score, cuts]
      rw [difference H i c ψ]
      have e : (slots (q + 1) : ℝ≥0∞) = slots q + 2 := by
        exact_mod_cast show slots (q + 1) = slots q + 2 by unfold slots; omega
      rw [e]
      exact combine (slots_pos q)
        (quadratic (Function.update H i c) signer verify k log (slots q) _ _ _)
        (ih q hq.2 _ _)
  | measure label k ih =>
    simp only [score, cuts, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => ih y q (hq y) _ _
  | draw μ k ih =>
    rw [score, cuts, scale]
    exact mean_mono μ fun y => ih y q (hq y) _ _
  | sign m k ih =>
    rw [score, cuts, scale]
    exact mean_mono _ fun σ => ih σ q (hq σ) _ _

end
end QROM.Program
