module

public import Foundation.Isogeny.CTIDH.Sampler

/-!
# CTIDH batch layout and the full key distribution
-/

@[expose] public section

open Foundation.Probability Filter Topology
open scoped ENNReal

namespace CTIDH
noncomputable section

/-- Public partition and one-norm bounds. -/
structure Layout where
  /-- Number of batches. -/
  batches : ℕ
  /-- Number of primes in each batch. -/
  width : Fin batches → ℕ
  /-- A dummy operation can always pick a prime. -/
  positive : ∀ i, 0 < width i
  /-- Public one-norm budget for each batch. -/
  radius : Fin batches → ℕ

namespace Layout

variable (L : Layout)

/-- One signed ball per batch, with no cross-batch constraint. -/
abbrev Secret := ∀ i, Ball (L.width i) (L.radius i)

/-- Uniform distribution on the entire CTIDH key space. -/
def keygen : PMF L.Secret := uniform L.Secret

theorem keygen_mass (sk : L.Secret) :
    L.keygen sk = ∏ i, uniform (Ball (L.width i) (L.radius i)) (sk i) := by
  simp only [keygen, uniform, PMF.uniformOfFintype_apply]
  rw [Fintype.card_pi, Nat.cast_prod, ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (ENNReal.natCast_ne_top _)

/-- Independent batch trials with a common retry cutoff. -/
def sampledMass (B k : ℕ) [NeZero B] (sk : L.Secret) : ℝ≥0∞ :=
  ∏ i, retry (trial (L.width i) (L.radius i) B) k (some (sk i))

theorem sampledMass_eq (B k : ℕ) [NeZero B]
    (size : ∀ i, L.width i + L.radius i ≤ B) (sk : L.Secret) :
    L.sampledMass B k sk =
      (∏ i, (1 - trial (L.width i) (L.radius i) B none ^ k)) * L.keygen sk := by
  rw [keygen_mass, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => trial_uniform (size i) k (sk i)

theorem sampledMass_limit (B : ℕ) [NeZero B]
    (size : ∀ i, L.width i + L.radius i ≤ B) (sk : L.Secret) :
    Tendsto (fun k => L.sampledMass B k sk) atTop (𝓝 (L.keygen sk)) := by
  rw [keygen_mass]
  exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => trial_limit (size i) (sk i))
    (fun i _ => PMF.apply_ne_top _ _)

end Layout
end
end CTIDH
