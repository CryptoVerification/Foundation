module

public import Foundation.Isogeny.SQIsign.Wire.HashBounds
public import Foundation.Isogeny.SQIsign.Wire.HashQuantum
public import Foundation.SQIsign.Security

/-!
# Asymptotic transfer for the byte interfaces

Classical privacy and relation classes are explicit and use the translated
programs. The quantum premise concerns identification on the same byte
register, with classical signatures.
-/

@[expose] public section

namespace SQIsign.Wire

open FiatShamir Foundation.Probability Filter
open scoped ENNReal
noncomputable section

variable {S : Nat → Suite} (I : ∀ n, Interface (S n))

/-- Byte-only programs with polynomial bounds on all hash and signing requests. -/
structure HashFamily where
  /-- Programs receive the public bytes before their first request. -/
  attack : Nat → Bytes → HashAttack
  /-- Hash and signing budgets respectively. -/
  hashes : Nat → Nat
  /-- Signing budget. -/
  signs : Nat → Nat
  /-- Polynomial total hash budget, including malformed queries. -/
  polyHash : PolynomiallyBounded hashes
  /-- Polynomial total signing budget. -/
  polySign : PolynomiallyBounded signs
  /-- Every possible response branch is bounded. -/
  bounded : ∀ n x, (attack n ((I n).key x)).Bounded (hashes n) (signs n)

/-- Explicit byte-to-typed translation followed by the existing expansion. -/
def HashFamily.expanded (A : HashFamily I) :
    AdversaryFamily eufCma (instances (protocols S) (fun _ => Bytes)) :=
  fun n x => (S n).expand x ((I n).translated (A.attack n) x)

/-- Security under computational premises for the actual observer and solver.
The query bounds alone impose no cost model on private operations. -/
theorem hash_secure (A : HashFamily I)
    (G : ∀ n, Geometry (S n)) (two : ∀ n, (G n).TwoOpenings)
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
    (observer : tests A.signs (fun n =>
      (S n).protocol.observer (A.expanded I n) (A.hashes n)))
    (solver : solvers A.signs (fun n => (S n).protocol.solver ((G n).sound (two n))
      ((G n).simulator (body n)) (A.expanded I n) (A.hashes n))) :
    Negligible (fun n => winProb ((I n).hashGame (A.attack n))) := by
  have zk : HintWHVZK (protocols S) (fun n => (G n).hsim)
      (fun n => (G n).simulator (body n)) tests := by
    intro q pq D hD
    exact Negligible.mono (fun n => (G n).gap (μ n) (mixing n) _ (q n) (D n))
      ((privacy q pq D hD).add (near.mul_polynomial pq))
  let C : AdversaryClass eufCma := ⟨fun _ B => HEq B (A.expanded I)⟩
  have general : SecureOnWithin eufCma C (instances (protocols S) (fun _ => Bytes)) := by
    apply FiatShamir.secure (protocols S) (fun _ => Bytes) C
      (fun n => (G n).spread (μ n) (mixing n) (law n) (mass n))
      (light.add near) (challenge_negligible S bits) (fun n => (G n).sound (two n)) zk hard
    intro B hB
    have eq : B = A.expanded I := eq_of_heq hB
    subst B
    exact ⟨A.hashes, A.signs, A.polyHash, A.polySign,
      fun n x => (I n).hash_bounded _ _ _ _ (A.bounded n x), observer, solver⟩
  simp_rw [Interface.hashProtocol_eq]
  exact general (A.expanded I) HEq.rfl

variable (length : Nat → Nat) (W : Nat → Type) [∀ n, Fintype (W n)]

/-- Quantum families with a public byte cap and polynomial coherent-query budget. -/
structure HashQuantumFamily where
  /-- Initial state of the full byte-address register. -/
  idle : ∀ n, QROM.Basis (Address (S n).params (length n)) (S n).params.bits (W n)
  /-- Classical input key, coherent byte-address queries, classical signing. -/
  attack : ∀ n, Bytes → HashQuantum (S n) (length n) (W n)
  /-- Branchwise coherent-query budget. -/
  queries : Nat → Nat
  /-- Polynomial growth of the budget. -/
  polynomial : PolynomiallyBounded queries
  /-- Each branch respects the budget. -/
  bounded : ∀ n x, (attack n ((I n).key x)).Queries (queries n)

/-- Conditional QROM security with the same finite byte addresses in both games. -/
theorem hash_quantum_secure (A : HashQuantumFamily I length W)
    (identification : Negligible (fun n =>
      (I n).hashIdentificationWin (A.idle n) (A.attack n) (A.queries n))) :
    Negligible (fun n => (I n).hashQuantumWin (A.idle n) (A.attack n)) := by
  have poly := (((PolynomiallyBounded.const 2).mul A.polynomial).add (.const 1)).pow 2
  exact Negligible.mono (fun n => (I n).hash_quantum_bound (A.idle n) (A.attack n)
    (A.queries n) (A.bounded n)) (identification.mul_polynomial poly)

end
end SQIsign.Wire
