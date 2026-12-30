module

public import Foundation.Isogeny.SQIsign.Wire.Game
public import Foundation.SQIsign.Bounds

/-!
# Classical ROM bound for arbitrary submitted byte strings
-/

@[expose] public section

namespace SQIsign.Wire

open FiatShamir Foundation.Probability
open scoped ENNReal
noncomputable section

variable {S : Suite} {M : Type}

/-- Bounds on the number of hash and signing requests on each branch. -/
def Attack.Bounded : Attack S M → Nat → Nat → Prop
  | .submit .., _, _ => True
  | .hash _ k, h, q => 0 < h ∧ ∀ c, Bounded (k c) (h - 1) q
  | .sign _ k, h, q => 0 < q ∧ ∀ b, Bounded (k b) h (q - 1)
  | .draw _ k, h, q => ∀ y, Bounded (k y) h q

namespace Interface

variable (I : Interface S)

/-- The encoding and final parsing steps leave both query budgets unchanged. -/
theorem bounded (x : S.Key) (p : Attack S M) (h q : Nat) (limit : p.Bounded h q) :
    S.protocol.Bounded (S.expand x (I.typed x p)) h q := by
  induction p generalizing h q with
  | submit => trivial
  | draw μ k ih =>
    rw [Attack.Bounded] at limit
    rw [typed, Suite.expand, Sigma.Bounded]
    exact fun y => ih y _ _ (limit y)
  | sign m k ih =>
    rw [Attack.Bounded] at limit
    rw [typed, Suite.expand, Sigma.Bounded]
    exact ⟨limit.1, fun σ => ih (I.encode σ.2) _ _ (limit.2 _)⟩
  | hash i k ih =>
    rw [Attack.Bounded] at limit
    erw [typed, Suite.expand, Sigma.Bounded]
    exact ⟨limit.1, fun c => ih c _ _ (limit.2 c)⟩

/-- Explicit finite bound under the same computational and distributional
premises as the typed theorem, for programs that see and submit bytes. -/
theorem bound (G : Geometry S) (two : G.TwoOpenings) (body : S.Key → G.Hint → PMF S.Body)
    (μ : PMF S.Curve) (A : Bytes → Attack S M) (h q : Nat)
    {ρ δ β η : ℝ≥0∞}
    (law : ∀ k ∈ S.keygen.support, (S.commit k.1 k.2).map Prod.fst = μ)
    (mass : ∀ a, eventProb G.stationary (· = a) ≤ ρ)
    (mixing : Close μ G.stationary δ)
    (budget : ∀ x, (A (I.key x)).Bounded h q)
    (privacy : S.protocol.gap (G.hints μ) (G.simulator body) q
      (S.protocol.observer (fun x => S.expand x (I.typed x (A (I.key x)))) h) ≤ β)
    (oneEnd : S.protocol.relationAdv G.OneEnd G.hsim q
        (S.protocol.solver (G.sound two) (G.simulator body)
          (fun x => S.expand x (I.typed x (A (I.key x)))) h) +
      ((2 ^ S.params.bits : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (I.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * (β + q * δ + η) +
      q * (((h + q : Nat) : ℝ≥0∞) * (ρ + δ)) := by
  rw [I.game_eq]
  exact G.bound two body μ _ h q law mass mixing
    (fun x => I.bounded x _ _ _ (budget x)) privacy oneEnd

end Interface
end
end SQIsign.Wire
