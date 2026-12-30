module

public import Foundation.SQIsign.Quantum
public import Foundation.QROM.Identification

/-!
# Conditional quantum EUF-CMA for the compressed v3.0 format

This theorem uses an active identification assumption with classical signing
access. It does not use classical special soundness against a quantum prover.
-/

@[expose] public section

namespace SQIsign.Suite

open QROM FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Suite) {M W : Type}

/-- Bind the first-stage commitment and message before the verifier chooses c.
Acceptance checks the compressed response against that commitment and challenge. -/
def opening (x : S.Key) (i : S.Curve × M) (c : S.Challenge) (m : M) (σ : S.Signature) :
    Bool := decide ((S.recover x σ).map (fun a => (a, m)) = some i ∧ σ.1 = c)

theorem opening_message (x : S.Key) (i : S.Curve × M) (c : S.Challenge)
    (m : M) (σ : S.Signature) (h : S.opening x i c m σ = true) : m = i.2 := by
  obtain ⟨e, _⟩ := of_decide_eq_true h
  cases hr : S.recover x σ <;> simp [hr] at e
  simp [← e]

private theorem local_sign (x : S.Key) (w : S.Secret) (H H' : S.Curve × M → S.Challenge)
    (i : S.Curve × M) (same : ∀ j, j ≠ i → H j = H' j) (m : M) (hm : m ≠ i.2) :
    (S.sign x w m).run H = (S.sign x w m).run H' := by
  have e (a : S.Curve) : H (a, m) = H' (a, m) :=
    same _ fun eq => hm (congrArg Prod.snd eq)
  simp only [sign, Query.run, e]

variable [Fintype S.Curve] [Fintype M] [Fintype W]

theorem opening_sum (x : S.Key) (H : S.Curve × M → S.Challenge) (m : M)
    (σ : S.Signature) :
    (∑ i, if S.opening x i (H i) m σ then (1 : ℝ≥0∞) else 0) =
      if S.verdict x H m σ then 1 else 0 := by
  cases he : S.recover x σ with
  | none => simp [opening, verdict, he]
  | some a =>
    rw [Finset.sum_eq_single (a, m)]
    · simp [opening, verdict, he]
    · intro j _ ne
      simp [opening, he, Ne.symm ne]
    · simp

/-- Success against an independent verifier challenge at a measured position.
The same original signer answers all classical signing requests. -/
def identificationWin (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q : Nat) : ℝ≥0∞ :=
  mean S.keygen fun k => (A k.1).identify (fun H m => (S.sign k.1 k.2 m).run H)
    (S.opening k.1) q (ket idle)

theorem identification_le_one (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q : Nat) (budget : ∀ x, (A x).Queries q) : S.identificationWin idle A q ≤ 1 := by
  unfold identificationWin
  rw [← mean_const S.keygen 1]
  apply mean_mono
  intro k
  apply le_trans _ (mass_ket idle).le
  apply QROM.Program.identify_le _ _ _ _ _ (budget k.1)
  intro c m σ i j hi hj
  exact Option.some.inj ((of_decide_eq_true hi).1.symm.trans (of_decide_eq_true hj).1)

/-- Quadratic loss for *all* programs with at most q coherent queries.
The signer and signing history may be adaptive, with no bound on local gates. -/
theorem quantum_bound (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q : Nat) (budget : ∀ x, (A x).Queries q) :
    S.quantumWin idle A ≤ (((2 * q + 1) ^ 2 : Nat) : ℝ≥0∞) * S.identificationWin idle A q := by
  unfold quantumWin identificationWin
  rw [QROM.scale]
  apply mean_mono
  intro k
  have r := QROM.Program.reduction (I := S.Curve × M) (b := S.params.bits) (W := W)
    (fun H m => (S.sign k.1 k.2 m).run H) (S.opening k.1) Prod.snd
    (S.verdict k.1) (S.opening_sum k.1) (S.opening_message k.1) (S.local_sign k.1 k.2)
    (A k.1) q (budget k.1) (ket idle)
  refine le_trans ?_ r
  apply le_of_eq
  apply congrArg (fun μ => mean μ (fun H => QROM.Program.score H
    (fun m => (S.sign k.1 k.2 m).run H) (S.verdict k.1 H) (A k.1) [] (ket idle)))
  exact congrArg (fun t => @uniform (S.Curve × M → S.Challenge) t _) (Subsingleton.elim _ _)

end
end SQIsign.Suite

namespace SQIsign

open scoped ENNReal

variable (S : Nat → Suite) (M W : Nat → Type) [∀ n, Fintype (S n).Curve]
  [∀ n, Fintype (M n)] [∀ n, Fintype (W n)]

/-- A family of coherent adversaries with a polynomial query budget. Resource
restrictions on local operations belong to the identification assumption. -/
structure QuantumFamily where
  /-- Initial basis vector. -/
  idle : ∀ n, (S n).Register (M n) (W n)
  /-- Code sees the public key, never the oracle table. -/
  attack : ∀ n, (S n).Key → (S n).Quantum (M n) (W n)
  /-- Maximum coherent queries on each execution. -/
  queries : Nat → Nat
  /-- Polynomial query growth. -/
  polynomial : PolynomiallyBounded queries
  /-- No branch exceeds the stated budget. -/
  bounded : ∀ n x, (attack n x).Queries (queries n)

/-- A class-wide quantum identification premise suffices. No algebraic
description of the adversary's curve outputs is required by the reduction. -/
theorem quantum_secure (allowed : QuantumFamily S M W → Prop)
    (identification : ∀ A, allowed A → Negligible (fun n =>
      (S n).identificationWin (A.idle n) (A.attack n) (A.queries n))) :
    ∀ A, allowed A → Negligible (fun n => (S n).quantumWin (A.idle n) (A.attack n)) := by
  intro A h
  have poly := (((PolynomiallyBounded.const 2).mul A.polynomial).add (.const 1)).pow 2
  exact Negligible.mono (fun n => (S n).quantum_bound (A.idle n) (A.attack n)
    (A.queries n) (A.bounded n)) ((identification A h).mul_polynomial poly)

end SQIsign
