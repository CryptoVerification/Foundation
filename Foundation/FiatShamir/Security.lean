module

public import Foundation.FiatShamir.Soundness

/-!
# Classical ROM security of Fiat–Shamir with hints

The computational model is a parameter. Closure requires membership proofs
for the two actual transformed algorithms, never an advantage inequality.
-/

@[expose] public section

namespace FiatShamir

open Foundation.Probability
open scoped ENNReal
noncomputable section

variable (S : Nat → Sigma) (M : Nat → Type) {H W : Nat → Type}

/-- The signature instances associated to this family. -/
def instances : InstanceFamily eufCma := fun n => ⟨S n, M n⟩

/-- Families of algorithms for the soundness relation. -/
abbrev Solvers (H W : Nat → Type) := ∀ n, (S n).Solver (H n) (W n)

/-- The relation remains hard given a polynomial number of independent hints. -/
def HardWithHints (R : ∀ n, (S n).Statement → W n → Prop)
    (hint : ∀ n, (S n).Statement → PMF (H n))
    (allowed : (Nat → Nat) → Solvers S H W → Prop) : Prop :=
  ∀ q, PolynomiallyBounded q → ∀ B, allowed q B →
    Negligible fun n => (S n).relationAdv (R n) (hint n) (q n) (B n)

private theorem of_square {f : Nat → ℝ≥0∞} (h : Negligible (fun n => f n ^ 2)) :
    Negligible f := by
  intro k
  filter_upwards [h (k + k + 1)] with n hn
  apply le_of_not_gt
  intro e
  have hs := (ENNReal.pow_lt_pow_left_iff (n := 2) (by decide)).mpr e
  have eq : invPoly (k + 1) n ^ 2 = invPoly (k + k + 1 + 1) n := by
    unfold invPoly
    rw [← ENNReal.inv_pow, ← pow_mul, show (k + 1) * 2 = k + k + 1 + 1 by omega]
  rw [eq] at hs
  exact hs.not_ge hn

/-- Security under an explicit class of classical adversaries. The simulator is
fixed before the quantifiers over tests and batch sizes. For a PPT interpretation
the supplied classes and closure proofs must enforce the chosen machine model. -/
theorem secure (C : AdversaryClass eufCma)
    {R : ∀ n, (S n).Statement → W n → Prop}
    {hint : ∀ n, (S n).Statement → PMF (H n)}
    {sim : ∀ n, (S n).Simulator (H n)}
    {tests : (Nat → Nat) → Observer S → Prop}
    {solvers : (Nat → Nat) → Solvers S H W → Prop}
    {δ : Nat → ℝ≥0∞}
    (spread : ∀ n, (S n).Spread (δ n)) (small : Negligible δ)
    (large : Negligible fun n => (S n).knowledgeError)
    (ss : ∀ n, (S n).SpecialSoundness (R n))
    (zk : HintWHVZK S hint sim tests) (hard : HardWithHints S R hint solvers)
    (closed : ∀ A : AdversaryFamily eufCma (instances S M),
      C.admissible (instances S M) A →
      ∃ h q : Nat → Nat, PolynomiallyBounded h ∧ PolynomiallyBounded q ∧
        (∀ n x, (S n).Bounded (A n x) (h n) (q n)) ∧
        tests q (fun n => (S n).observer (A n) (h n)) ∧
        solvers q (fun n => (S n).solver (ss n) (sim n) (A n) (h n))) :
    SecureOnWithin eufCma C (instances S M) := by
  intro A hA
  obtain ⟨h, q, ph, pq, bounds, ht, hb⟩ := closed A hA
  have gap := zk q pq _ ht
  have err := (hard q pq _ hb).add large
  have imp := of_square (Negligible.mono
    (fun n => (S n).hinted_sq (ss n) (hint n) (sim n) (A n) (h n) (q n)) err)
  have term := (gap.add imp).mul_polynomial (ph.add (PolynomiallyBounded.const 1))
  have collisions := (small.mul_polynomial (ph.add pq)).mul_polynomial pq
  exact Negligible.mono
    (fun n => (S n).withHints (hint n) (sim n) (A n) (h n) (q n) (bounds n) (spread n))
    (term.add collisions)

end
end FiatShamir
