module

public import Foundation.Isogeny.TwinDH.Security

/-!
# GA-Twin-HDH on a fixed roster

The finite and asymptotic bounds use the same two-sided decision-access
assumption for one group element per user as in the scalar GA-HDH game.
-/

@[expose] public section

namespace TwinDH

open GAHDH Isogeny.Hashed Foundation.Probability
open scoped Classical ENNReal
noncomputable section

section Fixed

variable {Id H C I G X S W : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
    {b q : Nat} (ρ : Roster H C Id)
    [Fintype H] [Fintype C] [Fintype I] [Fintype Id] [Fintype X] [Fintype W]
    [Fintype S] [Nonempty S] (x : X) (key : S → G) (extra : PMF (H → I → G))
    (A : Adversary ρ I X W b q)

/-- One genuine public-key pair suffices in the assumption for each term. -/
theorem multi {δ : ℝ≥0∞}
    (h : ∀ p, success ρ x key p (experiment ρ x key extra A p) ≤ δ) :
    (game ρ x key extra A).visits ≤ ((q + 1 : Nat) : ℝ≥0∞) *
      (((Fintype.card H) ^ 2 : Nat) : ℝ≥0∞) * δ := by
  rw [mul_assoc]
  exact (reduction ρ x key extra A).trans (mul_le_mul_right (roster_le ρ _ h) _)

/-- Finite QROM bound for joint key indistinguishability. -/
theorem bound (m : Nat) (hm : 0 < m) (ε : ℝ≥0∞)
    (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    let w := ((q + 1 : Nat) : ℝ≥0∞) *
      ∑ p : Pair ρ, success ρ x key p (experiment ρ x key extra A p)
    (game ρ x key extra A).advantage ≤ ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w) :=
  ((game ρ x key extra A).estimate.mono (reduction ρ x key extra A)).bound m hm ε small

end Fixed

variable {Id H C I G X S W : Nat → Type} [∀ n, LinearOrder (Id n)]
  [∀ n, CommGroup (G n)] [∀ n, MulAction (G n) (X n)] [∀ n, Fintype (I n)]
  [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, Fintype (H n)] [∀ n, Fintype (C n)]
  [∀ n, Fintype (X n)] [∀ n, Fintype (Id n)] [∀ n, Fintype (W n)]
  {b q : Nat → Nat} (ρ : ∀ n, Roster (H n) (C n) (Id n))
  (x : ∀ n, X n) (key : ∀ n, S n → G n) (extra : ∀ n, PMF (H n → I n → G n))

/-- All honest test keys together, with polynomially many users and queries. -/
theorem secure (A : ∀ n, Adversary (ρ n) (I n) (X n) (W n) (b n) (q n))
    (queries : PolynomiallyBounded q)
    (users : PolynomiallyBounded (fun n => Fintype.card (H n)))
    {admit : ∀ n, Double (Id n) (X n) → Prop} {δ : Nat → ℝ≥0∞}
    (hard : Strong ρ x key admit δ) (rare : Negligible δ)
    (closed : ∀ n p, admit n (experiment (ρ n) (x n) (key n) (extra n) (A n) p)) :
    Negligible (fun n => (game (ρ n) (x n) (key n) (extra n) (A n)).advantage) := by
  apply Isogeny.Hashed.secure
    (fun n => (game (ρ n) (x n) (key n) (extra n) (A n)).estimate) queries
  refine Negligible.mono ?_ (rare.mul_polynomial ((queries.add (.const 1)).mul (users.pow 2)))
  intro n
  rw [Nat.cast_mul]
  exact multi _ _ _ _ _ (fun p => hard n p _ (closed n p))

end
end TwinDH
