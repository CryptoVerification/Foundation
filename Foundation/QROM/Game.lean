module

public import Foundation.QROM.Oracle
public import Foundation.FiatShamir.Expectation

/-!
# Quantum hash access with a classical signing oracle

Programs are fixed before a function is sampled. A signing request is a
classical message and may depend on earlier measurements. The quantum state
persists across the signing call.
-/

@[expose] public section

namespace QROM

open FiatShamir
open scoped Classical ENNReal
noncomputable section

/-- Finite-register interaction. Only the interpreter receives the function H. -/
inductive Program (I : Type) (b : Nat) (W M Sig : Type) [Fintype I] [Fintype W] :
    Type 1 where
  /-- Classically submit the output of the algorithm. -/
  | submit (m : M) (σ : Sig)
  /-- Apply a fixed local gate. -/
  | gate (g : Gate (Basis I b W)) (k : Program I b W M Sig)
  /-- One coherent hash query. -/
  | query (k : Program I b W M Sig)
  /-- A projective measurement with classical control. -/
  | measure {Y : Type} [Fintype Y] (label : Basis I b W → Y) (k : Y → Program I b W M Sig)
  /-- Independent private classical randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Program I b W M Sig)
  /-- An adaptive classical request. -/
  | sign (m : M) (k : Sig → Program I b W M Sig)

namespace Program

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]

/-- Subnormalized acceptance probability for one fixed function and signing key. -/
def score (H : I → BitVec b) (signer : M → PMF Sig) (verify : M → Sig → Bool) :
    Program I b W M Sig → List M → (Basis I b W → ℂ) → ℝ≥0∞
  | .submit m σ, log, ψ => if m ∈ log then 0 else if verify m σ then mass ψ else 0
  | .gate g k, log, ψ => score H signer verify k log (g.act ψ)
  | .query k, log, ψ => score H signer verify k log ((oracle H).act ψ)
  | @measure _ _ _ _ _ _ _ Y _ label k, log, ψ =>
    ∑ y : Y, score H signer verify (k y) log (project label y ψ)
  | .draw μ k, log, ψ => mean μ fun y => score H signer verify (k y) log ψ
  | .sign m k, log, ψ => mean (signer m) fun σ => score H signer verify (k σ) (m :: log) ψ

variable (H : I → BitVec b) (signer : M → PMF Sig) (verify : M → Sig → Bool)

/-- The game cannot create probability, even after adaptive partial measurements. -/
theorem score_le (p : Program I b W M Sig) (log : List M) (ψ : Basis I b W → ℂ) :
    score H signer verify p log ψ ≤ mass ψ := by
  induction p generalizing log ψ with
  | submit => rw [score]; split_ifs <;> simp
  | gate g k ih => exact (ih log _).trans (g.preserves ψ).le
  | query k ih => exact (ih log _).trans ((oracle H).preserves ψ).le
  | measure label k ih =>
    rw [score]
    exact (Finset.sum_le_sum fun y _ => ih y log _).trans (measurement label ψ).le
  | draw μ k ih =>
    rw [score]
    exact (mean_mono μ fun y => ih y log ψ).trans (mean_const μ _).le
  | sign m k ih =>
    rw [score]
    exact (mean_mono (signer m) fun σ => ih σ (m :: log) ψ).trans (mean_const _ _).le

@[simp] theorem score_zero (p : Program I b W M Sig) (log : List M) :
    score H signer verify p log 0 = 0 :=
  le_antisymm ((score_le H signer verify p log 0).trans mass_zero.le) zero_le

/-- Implement a classical query by preparation, one coherent call, measurement
and a classically controlled reset of a known basis state. -/
def fetch (idle : Basis I b W) (i : I) (k : BitVec b → Program I b W M Sig) :
    Program I b W M Sig :=
  .gate (permute (Equiv.swap idle (i, 0, idle.2.2))) <| .query <|
    .measure (fun a => a.2.1) fun c =>
      .gate (permute (Equiv.swap (i, c, idle.2.2) idle)) (k c)

/-- Every off-answer branch has zero weight. The continuation gets a clean register. -/
theorem score_fetch (idle : Basis I b W) (i : I)
    (k : BitVec b → Program I b W M Sig) (log : List M) :
    score H signer verify (fetch idle i k) log (ket idle) =
      score H signer verify (k (H i)) log (ket idle) := by
  simp only [fetch, score, permute_ket, Equiv.swap_apply_left, read, project_ket]
  rw [Finset.sum_eq_single (H i)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

end Program
end
end QROM
