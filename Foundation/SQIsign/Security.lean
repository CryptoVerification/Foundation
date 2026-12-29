module

public import Foundation.SQIsign.Bounds

/-!
# Conditional EUF-CMA for uniform classical SQIsign adversaries

The signing game itself uses transmitted signatures. The previous generic
theorem applies after expanding just the final submission.
-/

@[expose] public section

namespace SQIsign

open FiatShamir Foundation.Probability Filter
open scoped ENNReal
noncomputable section

variable {S : Nat → Suite} {M : Nat → Type} {E : ∀ n, Encoding (S n) (M n)}

/-- The indexed three-move protocol. -/
abbrev protocols (S : Nat → Suite) (n : Nat) := (S n).protocol

/-- Lift the realized attack to the general signature game. -/
def Program.expanded (P : Program S M E) :
    AdversaryFamily eufCma (instances (protocols S) M) :=
  fun n x => (S n).expand x (P.attack n x)

/-- Exactly the expansions of well-typed programs with a common interface. -/
def programs (E : ∀ n, Encoding (S n) (M n)) : AdversaryClass eufCma where
  admissible := fun _ A => ∃ P : Program S M E, HEq A P.expanded

/-- The two transformations whose membership in the chosen computational
classes must be proved. The instruction clock supplies both query bounds. -/
def Closed (E : ∀ n, Encoding (S n) (M n)) (G : ∀ n, Geometry (S n))
    (two : ∀ n, (G n).TwoOpenings) (body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body)
    (tests : (Nat → Nat) → Observer (protocols S) → Prop)
    (solvers : (Nat → Nat) →
      Solvers (protocols S) (fun n => (G n).Hint) (fun n => (G n).Map) → Prop) : Prop :=
  ∀ P : Program S M E,
    tests P.code.time (fun n => (S n).protocol.observer (P.expanded n) (P.code.time n)) ∧
    solvers P.code.time (fun n => (S n).protocol.solver ((G n).sound (two n))
      ((G n).simulator (body n)) (P.expanded n) (P.code.time n))

/-- Conditional classical ROM security via simulation hints (Problem 8.1.4).
The backend supplies the two-opening lemma, residual privacy at the real
commitment law, and hardness for the specified solver class. -/
theorem secure (G : ∀ n, Geometry (S n)) (two : ∀ n, (G n).TwoOpenings)
    (body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body)
    (μ : ∀ n, PMF (S n).Curve)
    {ρ δ : Nat → ℝ≥0∞}
    (bits : ∀ᶠ n in atTop, n ≤ (S n).params.bits)
    (law : ∀ n k, k ∈ (S n).keygen.support → ((S n).commit k.1 k.2).map Prod.fst = μ n)
    (mass : ∀ n a, eventProb (G n).stationary (· = a) ≤ ρ n)
    (mixing : ∀ n, Close (μ n) (G n).stationary (δ n))
    (light : Negligible ρ) (near : Negligible δ)
    {tests : (Nat → Nat) → Observer (protocols S) → Prop}
    {solvers : (Nat → Nat) →
      Solvers (protocols S) (fun n => (G n).Hint) (fun n => (G n).Map) → Prop}
    (privacy : HintWHVZK (protocols S) (fun n => (G n).hints (μ n))
      (fun n => (G n).simulator (body n)) tests)
    (hard : HardWithHints (protocols S) (fun n => (G n).OneEnd) (fun n => (G n).hsim)
      solvers)
    (closed : Closed E G two body tests solvers) (P : Program S M E) :
    Negligible (fun n => winProb ((S n).game (P.attack n))) := by
  have zk : HintWHVZK (protocols S) (fun n => (G n).hsim)
      (fun n => (G n).simulator (body n)) tests := by
    intro q pq D hD
    exact Negligible.mono (fun n => (G n).gap (μ n) (mixing n) _ (q n) (D n))
      ((privacy q pq D hD).add (near.mul_polynomial pq))
  have general : SecureOnWithin eufCma (programs E) (instances (protocols S) M) := by
    apply FiatShamir.secure (protocols S) M (programs E)
      (fun n => (G n).spread (μ n) (mixing n) (law n) (mass n))
      (light.add near) (challenge_negligible S bits) (fun n => (G n).sound (two n)) zk hard
    rintro A ⟨Q, hQ⟩
    have eq : A = Q.expanded := eq_of_heq hQ
    subst A
    exact ⟨Q.code.time, Q.code.time, Q.code.polynomial, Q.code.polynomial,
      fun n => (E n).bounded Q.code n (Q.attack n) (Q.runs n), closed Q⟩
  simp_rw [Suite.game_eq]
  exact general P.expanded ⟨P, HEq.rfl⟩

end
end SQIsign
