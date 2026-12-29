module

public import Foundation.QROM.Game
public import Foundation.SQIsign.Game

/-!
# Finite-register SQIsign game with quantum hash access

One function per key is shared by coherent queries, classical signing and
verification. The embedding theorem concerns classical adversaries only.
-/

@[expose] public section

namespace SQIsign.Suite

open QROM FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Suite) {M W : Type} [Fintype S.Curve] [Fintype M] [Fintype W]

/-- A quantum adversary with a finite workspace and classical signing access. -/
abbrev Quantum (M W : Type) [Fintype M] [Fintype W] :=
  QROM.Program (S.Curve × M) S.params.bits W M S.Signature

/-- Register basis for the single-key hash domain. -/
abbrev Register (M W : Type) := Basis (S.Curve × M) S.params.bits W

/-- Deterministic verification under the sampled function. -/
def verdict (x : S.Key) (H : S.Curve × M → S.Challenge) (m : M) (σ : S.Signature) : Bool :=
  match S.recover x σ with
  | none => false
  | some a => decide (σ.1 = H (a, m))

/-- Average over the key and the uniform function, not over measured inputs. -/
def quantumWin (idle : S.Register M W) (A : S.Key → S.Quantum M W) : ℝ≥0∞ :=
  mean S.keygen fun k => mean (uniform (S.Curve × M → S.Challenge)) fun H =>
    QROM.Program.score H (fun m => (S.sign k.1 k.2 m).run H) (S.verdict k.1 H)
      (A k.1) [] (ket idle)

theorem quantumWin_le_one (idle : S.Register M W) (A : S.Key → S.Quantum M W) :
    S.quantumWin idle A ≤ 1 := by
  have aux {X : Type} (μ : PMF X) (f : X → ℝ≥0∞) (h : ∀ x, f x ≤ 1) :
      mean μ f ≤ 1 := (mean_mono μ h).trans (mean_const μ _).le
  apply aux
  intro k
  apply aux
  intro H
  exact (QROM.Program.score_le _ _ _ _ _ _).trans (mass_ket idle).le

/-- Compile every classical hash request to a single coherent query with a
measurement and reset. This construction does not receive the sampled function. -/
def embed (idle : S.Register M W) : S.Attack M → S.Quantum M W
  | .submit m σ => .submit m σ
  | .draw μ k => .draw μ fun y => embed idle (k y)
  | .hash i k => .fetch idle i fun c => embed idle (k c)
  | .sign m k => .sign m fun σ => embed idle (k σ)

/-- Agreement at every fixed function, including repeated requests. -/
theorem embed_score (x : S.Key) (w : S.Secret) (H : S.Curve × M → S.Challenge)
    (idle : S.Register M W) (p : S.Attack M) (log : List M) :
    QROM.Program.score H (fun m => (S.sign x w m).run H) (S.verdict x H)
      (S.embed idle p) log (ket idle) = winProb ((S.play x w p log).run H) := by
  induction p generalizing log with
  | submit m σ =>
    by_cases hm : m ∈ log
    · simp [embed, QROM.Program.score, play, hm, Query.run]
    cases he : S.recover x σ with
    | none => simp [embed, QROM.Program.score, play, hm, verify, verdict, he, Query.run]
    | some a =>
      by_cases eq : σ.1 = H (a, m) <;>
        simp [embed, QROM.Program.score, play, hm, verify, verdict, he, Query.run, eq]
  | draw μ k ih =>
    simp only [embed, QROM.Program.score, play, Query.run, win_bind, ih]
  | hash i k ih =>
    rw [embed, QROM.Program.score_fetch]
    exact ih _ _
  | sign m k ih =>
    rw [embed, QROM.Program.score, play]
    change _ = winProb (((S.sign x w m) >>= fun σ => S.play x w (k σ) (m :: log)).run H)
    simp only [Query.run_bind, win_bind, ih]

/-- The classical restriction of this QROM game gives exactly the original
lazy ROM success probability. No quantum security implication is assumed. -/
theorem classical_eq (idle : S.Register M W) (A : S.Key → S.Attack M) :
    S.quantumWin idle (fun x => S.embed idle (A x)) = winProb (S.game A) := by
  rw [game, win_bind]
  apply congrArg (mean S.keygen)
  funext k
  rw [← ROM.eager_lazy, win_bind]
  exact congrArg (mean _) (funext fun H => S.embed_score k.1 k.2 H idle (A k.1) [])

end
end SQIsign.Suite
