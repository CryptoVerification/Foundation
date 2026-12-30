module

public import Foundation.Isogeny.Twin.Protocol

/-!
# Active security of GA-Twin-HEG

This bound is under the same strong decision-access assumption as GA-HEG.
It works for arbitrary independent tail distributions, without a uniformity
approximation or a new vector-valued search assumption.
-/

@[expose] public section

namespace Twin

open Isogeny.Hashed FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {G I X W : Type} [CommGroup G] [MulAction G X] {b q : Nat}

/-- Discard a measured entry unless all locally known components agree. -/
def project (u : I → G) : Option (Input I X) → Option (X × X)
  | none => none
  | some (y, z, t) => if (fun i => u i • y) = t then some (y, z) else none

theorem fiber (u : I → G) (y z : X) (i : Option (Input I X)) :
    some (y, z) = project u i ↔ some (y, z, fun a => u a • y) = i := by
  rcases i with _ | ⟨c, w, t⟩
  · simp [project]
  simp only [project]
  split
  next e =>
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1, h.2, by rw [h.1, e]⟩, fun h => ⟨h.1, h.2.1⟩⟩
  next e =>
    simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, false_iff]
    rintro ⟨rfl, rfl, h⟩
    exact e h

theorem projected (u : I → G) (μ : PMF (Option (Input I X))) (y z : X) :
    μ.map (project u) (some (y, z)) = μ (some (y, z, fun a => u a • y)) := by
  simp [PMF.map_apply, fiber]

variable [Fintype I] [Fintype X] [Fintype W]
    (x : X) (key coins : PMF G) (extra : PMF (I → G)) (A : Attack I X W b q)

/-- The first public key and predicate are the only external inputs beyond the ciphertext. -/
def measured : GAHEG.Search X := fun pk ct valid =>
  extra.bind fun u => ((routing ct valid u).sample
    (A (pk, fun i => u i • x) ct)).map (project u)

theorem visits : (game x key coins extra A).visits = ((q + 1 : Nat) : ℝ≥0∞) *
    GAHEG.success x key coins (measured x extra A) := by
  simp only [Game.visits, game, PMF.map, mean_bind, Function.comp_apply, mean_pure,
    GAHEG.success, QROM.scale]
  apply congrArg (mean key)
  funext g
  apply congrArg (mean coins)
  funext r
  have coord : measured x extra A (g • x) (r • x) (GAHEG.check g) (some (r • x, g • r • x)) =
      mean extra fun u => (((routing (r • x) (GAHEG.check g) u).sample
        (A (publish x (g, u)) (r • x))).map (project u)) (some (r • x, g • r • x)) := rfl
  rw [coord, QROM.scale]
  apply congrArg (mean extra)
  funext u
  rw [projected]
  have h := (exact_routing (g, u) (r • x)).visits (A (publish x (g, u)) (r • x))
  rw [Fintype.sum_unique] at h
  exact h

theorem ind_cca (m : Nat) (hm : 0 < m) (ε : ℝ≥0∞) (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    let w := ((q + 1 : Nat) : ℝ≥0∞) * GAHEG.success x key coins (measured x extra A)
    (game x key coins extra A).advantage ≤ ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  have h := (game x key coins extra A).estimate.bound m hm ε small
  rwa [visits] at h

section Family

variable {Group Point Index Work : Nat → Type} [∀ i, CommGroup (Group i)]
    [∀ i, MulAction (Group i) (Point i)] [∀ i, Fintype (Point i)] [∀ i, Fintype (Work i)]
    [∀ i, Fintype (Index i)] {bits queries : Nat → Nat}

/-- The query loss has no extra factor for the number of keys. Size and uniformity
of the whole program still enter the admissibility hypothesis. -/
theorem secure (base : ∀ i, Point i) (keys rands : ∀ i, PMF (Group i))
    (tails : ∀ i, PMF (Index i → Group i))
    (B : ∀ i, Attack (Index i) (Point i) (Work i) (bits i) (queries i))
    (poly : PolynomiallyBounded queries)
    {admissible : (∀ i, GAHEG.Search (Point i)) → Prop}
    (hard : GAHEG.Strong base keys rands admissible)
    (closed : admissible (fun i => measured (base i) (tails i) (B i))) :
    Negligible (fun i => (game (base i) (keys i) (rands i) (tails i) (B i)).advantage) := by
  apply Isogeny.Hashed.secure
    (fun i => (game (base i) (keys i) (rands i) (tails i) (B i)).estimate) poly
  simp_rw [visits]
  exact (hard _ closed).mul_polynomial (poly.add (.const 1))

end Family
end
end Twin
