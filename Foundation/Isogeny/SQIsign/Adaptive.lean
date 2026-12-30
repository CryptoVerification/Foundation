module

public import Foundation.Isogeny.SQIsign.Signer
public import Foundation.SQIsign.QuantumSecurity

/-!
# Replacing a classical signer in the presence of coherent hash queries
-/

@[expose] public section

namespace QROM.Program

open FiatShamir SQIsign
open scoped Classical ENNReal
noncomputable section

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]

/-- Count signing calls separately from uses of the coherent oracle. -/
def Signatures : Program I b W M Sig → Nat → Prop
  | .submit .., _ => True
  | .gate _ k, s | .query k, s => Signatures k s
  | @measure _ _ _ _ _ _ _ Y _ _ k, s => ∀ y : Y, Signatures (k y) s
  | .draw _ k, s => ∀ y, Signatures (k y) s
  | .sign _ k, s => 0 < s ∧ ∀ σ, Signatures (k σ) (s - 1)

/-- Replacing each classical response costs at most ε times the incoming
mass. Branching on a measurement therefore never multiplies the error. -/
theorem replace_signer (H : I → BitVec b) (p q : M → PMF Sig) (verify : M → Sig → Bool)
    {ε : ℝ≥0∞} (near : ∀ m, Loss (p m) (q m) ε)
    (A : Program I b W M Sig) (s : Nat) (budget : A.Signatures s)
    (log : List M) (ψ : Basis I b W → ℂ) :
    score H p verify A log ψ ≤ score H q verify A log ψ + mass ψ * (s * ε) := by
  induction A generalizing s log ψ with
  | submit => simp [score]
  | gate g k ih =>
    simpa only [score, g.preserves] using ih s budget log (g.act ψ)
  | query k ih =>
    simpa only [score, Gate.preserves] using ih s budget log ((oracle H).act ψ)
  | measure label k ih =>
    simp only [score]
    have e := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      ih y s (budget y) log (project label y ψ)
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, measurement] using e
  | draw μ k ih =>
    simp only [score]
    exact mean_le_loss μ fun y _ => ih y s (budget y) log ψ
  | sign m k ih =>
    rw [Signatures] at budget
    cases s with
    | zero => exact False.elim ((Nat.lt_irrefl 0) budget.1)
    | succ t =>
      simp only [score]
      have step := mean_le_loss (p m) fun σ _ =>
        ih σ t (budget.2 σ) (m :: log) ψ
      apply step.trans
      have e := near m _ _ fun σ => score_le H q verify (k σ) (m :: log) ψ
      rw [Nat.cast_succ, add_mul, one_mul, mul_add, add_comm (mass ψ * (t * ε)), ← add_assoc]
      exact add_le_add e le_rfl

end
end QROM.Program
