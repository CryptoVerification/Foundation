module

public import Foundation.Isogeny.SQIsign.Wire.HashGame
public import Foundation.Isogeny.SQIsign.Wire.Bounds

/-!
# Classical EUF-CMA bound for Algorithm 3.3 addresses
-/

@[expose] public section

namespace SQIsign.Wire

open CryptoOracle.RandomOracle FiatShamir Foundation.Probability
open scoped ENNReal
noncomputable section

/-- Count *all* adversarial queries, including malformed and unrelated strings. -/
def HashAttack.Bounded : HashAttack → Nat → Nat → Prop
  | .submit .., _, _ => True
  | .hash _ k, h, q => 0 < h ∧ ∀ b, Bounded (k b) (h - 1) q
  | .sign _ k, h, q => 0 < q ∧ ∀ b, Bounded (k b) h (q - 1)
  | .draw _ k, h, q => ∀ y, Bounded (k y) h q

namespace Interface

variable {S : Suite} (I : Interface S)

/-- Off-section queries are paid for by the original budget, even though
the translated program answers them using private draws. -/
theorem translate_bounded (x : S.Key) (p : HashAttack) (u : Table Bytes S.Challenge)
    (h q cap : Nat) (limit : p.Bounded h q) (le : h ≤ cap) :
    (I.translate x p u).Bounded cap q := by
  induction p generalizing u h q cap with
  | submit => trivial
  | draw μ k ih =>
    rw [HashAttack.Bounded] at limit
    rw [translate, Attack.Bounded]
    exact fun y => ih y _ _ _ _ (limit y) le
  | sign m k ih =>
    rw [HashAttack.Bounded] at limit
    rw [translate, Attack.Bounded]
    exact ⟨limit.1, fun b => ih b _ _ _ _ (limit.2 b) le⟩
  | hash b k ih =>
    rw [HashAttack.Bounded] at limit
    rw [translate]
    split
    · rw [Attack.Bounded]
      exact ⟨lt_of_lt_of_le limit.1 le, fun c =>
        ih _ _ _ _ _ (limit.2 _) (Nat.sub_le_sub_right le _)⟩
    · rw [Attack.Bounded]
      exact fun z => ih _ _ _ _ _ (limit.2 _) ((Nat.sub_le _ _).trans le)

theorem hash_bounded (A : Bytes → HashAttack) (x : S.Key) (h q : Nat)
    (budget : (A (I.key x)).Bounded h q) :
    S.protocol.Bounded (S.expand x (I.translated A x)) h q :=
  I.bounded x _ _ _ (I.translate_bounded x _ [] h q h budget le_rfl)

/-- The full Algorithm 3.3 byte interface preserves the classical ROM bound,
including arbitrary adaptive requests to the unrestricted random oracle. -/
theorem hash_bound (G : Geometry S) (two : G.TwoOpenings)
    (body : S.Key → G.Hint → PMF S.Body) (μ : PMF S.Curve) (A : Bytes → HashAttack)
    (h q : Nat) {ρ δ β η : ℝ≥0∞}
    (law : ∀ k ∈ S.keygen.support, (S.commit k.1 k.2).map Prod.fst = μ)
    (mass : ∀ a, eventProb G.stationary (· = a) ≤ ρ)
    (mixing : Close μ G.stationary δ)
    (budget : ∀ x, (A (I.key x)).Bounded h q)
    (privacy : S.protocol.gap (G.hints μ) (G.simulator body) q
      (S.protocol.observer (fun x => S.expand x (I.translated A x)) h) ≤ β)
    (oneEnd : S.protocol.relationAdv G.OneEnd G.hsim q
        (S.protocol.solver (G.sound two) (G.simulator body)
          (fun x => S.expand x (I.translated A x)) h) +
      ((2 ^ S.params.bits : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (I.hashGame A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * (β + q * δ + η) +
      q * (((h + q : Nat) : ℝ≥0∞) * (ρ + δ)) := by
  rw [I.hashGame_eq]
  exact G.bound two body μ _ h q law mass mixing
    (fun x => I.hash_bounded A x h q (budget x)) privacy oneEnd

end Interface
end
end SQIsign.Wire
