module

public import Foundation.Probability.Boolean
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# Three-move public-coin protocols

A single key is shared by all transcripts. Only the commitment, challenge and
response leave the prover. The soundness relation may use another witness type.
-/

@[expose] public section

namespace FiatShamir

open Foundation.Probability
open scoped ENNReal
noncomputable section

/-- Protocol data. Completeness is a separate obligation, independent of unforgeability. -/
structure Sigma where
  /-- Public statement and verification key. -/
  Statement : Type
  /-- Secret input to the prover. -/
  Witness : Type
  /-- First public message. -/
  Commitment : Type
  /-- Private state retained across the challenge. -/
  State : Type
  /-- Uniform verifier coins. -/
  Challenge : Type
  /-- Finite challenge alphabet. -/
  [finite : Fintype Challenge]
  /-- At least one challenge is available. -/
  [inhabited : Nonempty Challenge]
  /-- Last public message. -/
  Response : Type
  /-- Relation certified by the key generator. -/
  relation : Statement → Witness → Prop
  /-- Joint statement and witness law. -/
  generate : PMF (Statement × Witness)
  /-- Generated keys satisfy the relation. -/
  valid : ∀ k ∈ generate.support, relation k.1 k.2
  /-- First prover move. -/
  commit : Statement → Witness → PMF (Commitment × State)
  /-- Last prover move. -/
  respond : State → Challenge → PMF Response
  /-- Public verification predicate. -/
  check : Statement → Commitment → Challenge → Response → Bool

attribute [instance] Sigma.finite Sigma.inhabited

namespace Sigma

variable (S : Sigma)

/-- Public conversation, without private state. -/
abbrev Transcript := S.Commitment × S.Challenge × S.Response

/-- One honest conversation with fresh verifier coins. -/
def honest (x : S.Statement) (w : S.Witness) : PMF S.Transcript :=
  (S.commit x w).bind fun a => (uniform S.Challenge).bind fun c =>
    (S.respond a.2 c).bind fun r => PMF.pure (a.1, c, r)

/-- Perfect honest acceptance on the original relation. -/
def Complete : Prop :=
  ∀ x w, S.relation x w → ∀ t ∈ (S.honest x w).support, S.check x t.1 t.2.1 t.2.2 = true

/-- A point-mass bound on commitments, even conditional on the key. -/
def Spread (δ : ℝ≥0∞) : Prop :=
  ∀ k ∈ S.generate.support, ∀ a, eventProb (S.commit k.1 k.2) (·.1 = a) ≤ δ

/-- Probability of a repeated uniform challenge. -/
def knowledgeError : ℝ≥0∞ := (Fintype.card S.Challenge : ℝ≥0∞)⁻¹

/-- Two accepting answers for one commitment and distinct challenges give a witness.
The relation shares the original statement law, including when the witnesses differ. -/
structure SpecialSoundness {W : Type} (R : S.Statement → W → Prop) where
  /-- Extraction can fail outside the soundness precondition. -/
  extract : S.Statement → S.Commitment → S.Challenge → S.Response →
    S.Challenge → S.Response → Option W
  /-- On a valid pair the returned witness satisfies the target relation. -/
  sound : ∀ x a c r d s, c ≠ d → S.check x a c r = true → S.check x a d s = true →
    ∃ w, extract x a c r d s = some w ∧ R x w

/-- Independently repeat a fixed law. -/
def copies {X : Type} (μ : PMF X) : Nat → PMF (List X)
  | 0 => PMF.pure []
  | q + 1 => μ.bind fun x => (copies μ q).bind fun xs => PMF.pure (x :: xs)

/-- Public observation of the entire batch. -/
abbrev View := S.Statement × List S.Transcript

/-- One key per experiment, independent coins per transcript. -/
def real (q : Nat) : PMF S.View :=
  S.generate.bind fun k => (copies (S.honest k.1 k.2) q).bind fun ts => PMF.pure (k.1, ts)

/-- A simulator sees only the public input and a fresh auxiliary sample. -/
abbrev Simulator (H : Type) := S.Statement → H → PMF S.Transcript

/-- Simulated observations. Hints are hidden from the observer. -/
def simulated {H : Type} (hint : S.Statement → PMF H) (sim : S.Simulator H)
    (q : Nat) : PMF S.View :=
  S.generate.bind fun k =>
    (copies ((hint k.1).bind (sim k.1)) q).bind fun ts => PMF.pure (k.1, ts)

/-- Computational distinguishing gap for the entire batch. -/
def gap {H : Type} (hint : S.Statement → PMF H) (sim : S.Simulator H)
    (q : Nat) (D : S.View → PMF Bool) : ℝ≥0∞ :=
  probabilityGap (winProb ((S.real q).bind D)) (winProb ((S.simulated hint sim q).bind D))

/-- Exact per-key simulation suffices for all batch sizes. -/
theorem simulated_eq {H : Type} (hint : S.Statement → PMF H) (sim : S.Simulator H)
    (h : ∀ k ∈ S.generate.support, (hint k.1).bind (sim k.1) = S.honest k.1 k.2)
    (q : Nat) : S.simulated hint sim q = S.real q := by
  apply bind_congr_of_support
  intro k hk
  rw [h k hk]

end Sigma

variable (S : Nat → Sigma)

/-- A family of tests on the public batch. -/
abbrev Observer := ∀ n, (S n).View → PMF Bool

/-- Hint-assisted weak HVZK for one fixed simulator family and a class of tests.
The caller supplies the efficiency class, including any dependence on batch size. -/
def HintWHVZK {H : Nat → Type} (hint : ∀ n, (S n).Statement → PMF (H n))
    (sim : ∀ n, (S n).Simulator (H n)) (allowed : (Nat → Nat) → Observer S → Prop) : Prop :=
  ∀ q, PolynomiallyBounded q → ∀ D, allowed q D →
    Negligible fun n => (S n).gap (hint n) (sim n) (q n) (D n)

/-- Ordinary weak HVZK uses only the statement. -/
def WHVZK (sim : ∀ n, (S n).Statement → PMF (S n).Transcript)
    (allowed : (Nat → Nat) → Observer S → Prop) : Prop :=
  HintWHVZK S (fun _ _ => PMF.pure ()) (fun n x _ => sim n x) allowed

/-- A simulator that ignores its hint works for every hint distribution. -/
theorem WHVZK.withHints {sim : ∀ n, (S n).Statement → PMF (S n).Transcript}
    {allowed} (h : WHVZK S sim allowed) {H : Nat → Type}
    (hint : ∀ n, (S n).Statement → PMF (H n)) :
    HintWHVZK S hint (fun n x _ => sim n x) allowed := by
  intro q hq D hD
  simpa [Sigma.gap, Sigma.simulated] using h q hq D hD

end
end FiatShamir
