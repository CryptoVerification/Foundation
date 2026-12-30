module

public import Foundation.Isogeny.SQIsign.Wire.Game
public import Foundation.SQIsign.QuantumSecurity

/-!
# Quantum hash queries with classical wire signatures

Only classical inputs and outputs of the signing interface are encoded.
Local gates, the hash register, measurements and the incoming quantum
state are unchanged.
-/

@[expose] public section

namespace SQIsign.Wire

open QROM FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

/-- QROM interaction with classical byte strings as signatures. -/
abbrev Quantum (S : Suite) (M W : Type) [Fintype S.Curve] [Fintype M] [Fintype W] :=
  QROM.Program (S.Curve × M) S.params.bits W M Bytes

namespace Interface

variable {S : Suite} {M W : Type} (I : Interface S)

/-- Verification at a fixed hash function, rejecting malformed final candidates. -/
def verdict (x : S.Key) (H : S.Curve × M → S.Challenge) (m : M) (b : Bytes) : Bool :=
  match I.decode b with
  | none => false
  | some σ => S.verdict x H m σ

theorem verdict_eq (x : S.Key) (H : S.Curve × M → S.Challenge) (m : M) (b : Bytes) :
    I.verdict x H m b = S.verdict x H m (I.candidate x b) := by
  unfold verdict candidate
  cases I.decode b with
  | none => simp [Suite.verdict, Suite.recover, invalidMatrix_ne]
  | some σ => rfl

variable [Fintype S.Curve] [Fintype M] [Fintype W]

/-- Change the classical interface of the quantum program. -/
def quantum (x : S.Key) : Quantum S M W → S.Quantum M W
  | .submit m b => .submit m (I.candidate x b)
  | .gate g k => .gate g (quantum x k)
  | .query k => .query (quantum x k)
  | @Program.measure _ _ _ _ _ _ _ Y _ label k => .measure (Y := Y) label fun y => quantum x (k y)
  | .draw μ k => .draw μ fun y => quantum x (k y)
  | .sign m k => .sign m fun σ => quantum x (k (I.encode σ))

/-- No extra coherent queries are introduced. -/
theorem queries (x : S.Key) (p : Quantum S M W) (q : Nat) (h : p.Queries q) :
    (I.quantum x p).Queries q := by
  induction p generalizing q <;> simp only [quantum, Program.Queries] at * <;> grind

/-- Exact equality for every register state, history and fixed oracle. -/
theorem score_eq (x : S.Key) (w : S.Secret) (H : S.Curve × M → S.Challenge)
    (p : Quantum S M W) (log : List M) (ψ : S.Register M W → ℂ) :
    Program.score H (fun m => ((S.sign x w m).run H).map I.encode)
      (I.verdict x H) p log ψ =
    Program.score H (fun m => (S.sign x w m).run H) (S.verdict x H)
      (I.quantum x p) log ψ := by
  induction p generalizing log ψ with
  | submit m b => simp only [Program.score, quantum, I.verdict_eq]
  | gate g k ih => simp only [Program.score, quantum, ih]
  | query k ih => simp only [Program.score, quantum, ih]
  | measure label k ih => simp only [Program.score, quantum, ih]
  | draw μ k ih => simp only [Program.score, quantum, ih]
  | sign m k ih =>
    simp only [Program.score, quantum, PMF.map, mean_bind, Function.comp_def, mean_pure]
    exact congrArg (mean _) (funext fun σ => ih (I.encode σ) _ _)

/-- Success probability of the finite-register adversary receiving bytes. -/
def quantumWin (idle : S.Register M W) (A : Bytes → Quantum S M W) : ℝ≥0∞ :=
  mean S.keygen fun k => mean (uniform (S.Curve × M → S.Challenge)) fun H =>
    Program.score H (fun m => ((S.sign k.1 k.2 m).run H).map I.encode)
      (I.verdict k.1 H) (A (I.key k.1)) [] (ket idle)

theorem quantumWin_eq (idle : S.Register M W) (A : Bytes → Quantum S M W) :
    I.quantumWin idle A = S.quantumWin idle (fun x => I.quantum x (A (I.key x))) := by
  simp only [quantumWin, Suite.quantumWin, I.score_eq]

/-- Existing finite QROM bound with the same number of coherent queries. -/
theorem quantum_bound (idle : S.Register M W) (A : Bytes → Quantum S M W)
    (q : Nat) (budget : ∀ x, (A (I.key x)).Queries q) :
    I.quantumWin idle A ≤ (((2 * q + 1) ^ 2 : Nat) : ℝ≥0∞) *
      S.identificationWin idle (fun x => I.quantum x (A (I.key x))) q := by
  rw [I.quantumWin_eq]
  exact S.quantum_bound idle _ q fun x => I.queries x _ q (budget x)

end Interface
end
end SQIsign.Wire
