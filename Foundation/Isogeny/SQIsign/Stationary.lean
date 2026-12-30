module

public import Foundation.Isogeny.SQIsign.Quantum
public import Foundation.Isogeny.SQIsign.Joint
public import Foundation.Isogeny.SQIsign.Distribution

/-!
# Quantum identification at the stationary commitment law

The ideal distribution in the assumption no longer depends on the
secret commitment sampler. Both the mixing and the packaging errors
are charged before measure-and-reprogram.
-/

@[expose] public section

namespace SQIsign.Arithmetic.Joint

open Filter
open scoped ENNReal
noncomputable section

theorem quantum {S : Suite} {G : Geometry S} {R : Arithmetic S}
    {body : S.Key → G.Hint → PMF S.Body} {μ : PMF S.Curve} {ε : ℝ≥0∞}
    (J : R.Joint G body μ ε) (walk : WalkLaw G μ)
    {M W : Type} [Fintype S.Curve] [Fintype M] [Fintype W]
    (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q s : Nat) (hashes : ∀ x, (A x).Queries q) (signs : ∀ x, (A x).Signatures s) :
    S.quantumWin idle A ≤ ((2 * q + 1) ^ 2 : Nat) *
      G.publicWin body G.stationary idle A q + s * (ε + S.params.distance) :=
  J.correspondence.stationary walk.close idle A q s hashes signs

theorem secure {S : Nat → Suite} {M W : Nat → Type}
    [∀ n, Fintype (S n).Curve] [∀ n, Fintype (M n)] [∀ n, Fintype (W n)]
    {G : ∀ n, Geometry (S n)} {R : ∀ n, Arithmetic (S n)}
    {body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body}
    {μ : ∀ n, PMF (S n).Curve} {ε : Nat → ℝ≥0∞}
    (J : ∀ n, (R n).Joint (G n) (body n) (μ n) (ε n))
    (walk : ∀ n, WalkLaw (G n) (μ n)) (bits : ∀ᶠ n in atTop, n ≤ (S n).params.bits)
    (A : QuantumFamily S M W) (s : Nat → Nat) (poly : PolynomiallyBounded s)
    (bounded : ∀ n x, (A.attack n x).Signatures (s n)) (near : Negligible ε)
    (identification : Negligible (fun n =>
      (G n).publicWin (body n) (G n).stationary (A.idle n) (A.attack n) (A.queries n))) :
    Negligible (fun n => (S n).quantumWin (A.idle n) (A.attack n)) := by
  have mixing : Negligible (fun n => (S n).params.distance) := by
    apply Negligible.mono _ (challenge_negligible S bits)
    intro n
    rw [Parameters.distance, one_div, Suite.knowledgeError, ENNReal.inv_le_inv, Nat.cast_le]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have loss := (((PolynomiallyBounded.const 2).mul A.polynomial).add (.const 1)).pow 2
  exact Negligible.mono (fun n => (J n).quantum (walk n) (A.idle n) (A.attack n)
    (A.queries n) (s n) (A.bounded n) (bounded n))
      ((identification.mul_polynomial loss).add ((near.add mixing).mul_polynomial poly))

end
end SQIsign.Arithmetic.Joint
