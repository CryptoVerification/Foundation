module

public import Foundation.SQIsign.Curve
public import Foundation.SQIsign.Game

/-!
# The simulation-hint branch of SQIsign v3.0, Figure 4 and Problem 8.1.4

All arithmetic facts about the backend are explicit hypotheses. The OneEnd
relation uses the public curve sampled by key generation, not a fresh curve.
-/

@[expose] public section

namespace SQIsign

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

/-- Data needed to interpret isogenies and the two finite uniform draws. -/
structure Geometry (S : Suite) where
  /-- Nonsingular supersingular Montgomery curves over the quadratic field. -/
  coordinates : Coordinates S.Curve S.params.p
  /-- Isogenies identified by equality of maps, independent of encodings. -/
  Map : Type
  /-- Domain curve. -/
  source : Map → S.Curve
  /-- Codomain curve. -/
  target : Map → S.Curve
  /-- Isogeny degree. -/
  degree : Map → Nat
  /-- The kernel is cyclic. -/
  cyclic : Map → Prop
  /-- Multiplication by an integer on a particular curve. -/
  scalar : S.Curve → Int → Map
  /-- Scalar multiplication is an endomorphism of its argument. -/
  scalar_at : ∀ a z, source (scalar a z) = a ∧ target (scalar a z) = a
  /-- Efficient representation in the chosen backend. -/
  efficient : Map → Prop
  /-- Stationary curve law. -/
  stationary : PMF S.Curve
  /-- All response isogenies within the cutoff, without multiplicity. -/
  responses : S.Curve → S.Curve → Finset Map
  /-- Exact range of the first isogeny sampler. -/
  response_iff : ∀ a b φ, φ ∈ responses a b ↔
    source φ = a ∧ target φ = b ∧ Odd (degree φ) ∧ degree φ < 2 ^ (S.params.exponent - 1)
  /-- Auxiliary cyclic isogenies from the commitment. -/
  auxiliary : S.Curve → Nat → Finset Map
  /-- Exact range of the second isogeny sampler. -/
  auxiliary_iff : ∀ b d ψ, ψ ∈ auxiliary b d ↔
    source ψ = b ∧ cyclic ψ ∧ degree ψ = 2 ^ S.params.exponent - d
  /-- The second draw exists on every reachable successful first draw. -/
  available : ∀ a b φ, φ ∈ responses a b → (auxiliary b (degree φ)).Nonempty

namespace Geometry

variable {S : Suite} (G : Geometry S)

/-- Lemma 8.1.2 uses a non-scalar endomorphism of degree at most p⁴. -/
def OneEnd (x : S.Key) (α : G.Map) : Prop :=
  G.source α = x.1 ∧ G.target α = x.1 ∧ G.efficient α ∧ G.degree α ≤ S.params.p ^ 4 ∧
    ∀ z, α ≠ G.scalar x.1 z

/-- The failure branch retains both the challenge and the sampled commitment. -/
abbrev Hint := S.Challenge × S.Curve × Option (G.Map × G.Map)

/-- Complete the two conditionally uniform isogeny samples of Figure 4. -/
def complete (x : S.Key) (c : S.Challenge) (b : S.Curve) : PMF G.Hint :=
  let a := S.quotient x c
  if h : (G.responses a b).Nonempty then
    (PMF.uniformOfFinset (G.responses a b) h).bindOnSupport fun φ hφ =>
      (PMF.uniformOfFinset (G.auxiliary b (G.degree φ))
        (G.available a b φ ((PMF.mem_support_uniformOfFinset_iff h φ).mp hφ))).map
          fun ψ => (c, b, some (φ, ψ))
  else PMF.pure (c, b, none)

/-- Commitment law is explicit so the mixing step can change only that draw. -/
def hints (μ : PMF S.Curve) (x : S.Key) : PMF G.Hint :=
  (uniform S.Challenge).bind fun c => μ.bind (G.complete x c)

/-- The simulation hint distribution uses a stationary commitment. -/
def hsim : S.Key → PMF G.Hint := G.hints G.stationary

/-- Do not condition away missing responses. -/
theorem missing (x : S.Key) (c : S.Challenge) (b : S.Curve)
    (h : G.responses (S.quotient x c) b = ∅) :
    G.complete x c b = PMF.pure (c, b, none) := by
  simp [complete, h]

/-- The successful branch has both required endpoints, the odd degree cutoff,
and the complementary cyclic degree. -/
theorem hsim_valid (x : S.Key) (c : S.Challenge) (b : S.Curve) (φ ψ : G.Map)
    (h : (c, b, some (φ, ψ)) ∈ (G.hsim x).support) :
    (G.source φ = S.quotient x c ∧ G.target φ = b ∧ Odd (G.degree φ) ∧
      G.degree φ < 2 ^ (S.params.exponent - 1)) ∧
    (G.source ψ = b ∧ G.cyclic ψ ∧ G.degree ψ = 2 ^ S.params.exponent - G.degree φ) := by
  rw [hsim, hints, PMF.mem_support_bind_iff] at h
  obtain ⟨c', _, h⟩ := h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨b', _, h⟩ := h
  unfold complete at h
  dsimp only at h
  split at h
  next hn =>
    rw [PMF.mem_support_bindOnSupport_iff] at h
    obtain ⟨f, hf, h⟩ := h
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨g, hg, eq⟩ := h
    simp only [Prod.mk.injEq, Option.some.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    exact ⟨(G.response_iff _ _ _).mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hf),
      (G.auxiliary_iff _ _ _).mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hg)⟩
  · simp at h

/-- A compressed-signature formulation of the arithmetic lemma required
from a backend. Both recoveries must yield the same commitment. -/
structure TwoOpenings where
  /-- The backend's special soundness map. -/
  witness : S.Key → S.Signature → S.Signature → Option G.Map
  /-- Soundness is needed only on successful and distinct openings. -/
  valid : ∀ x a σ τ, σ.1 ≠ τ.1 → S.recover x σ = some a → S.recover x τ = some a →
    ∃ α, witness x σ τ = some α ∧ G.OneEnd x α

/-- Convert the arithmetic premise into the generic special soundness rule. -/
def sound (two : G.TwoOpenings) : S.protocol.SpecialSoundness G.OneEnd where
  extract := fun x _ _ σ _ τ => two.witness x σ τ
  sound := by
    intro x a c σ d τ ne hs ht
    obtain ⟨he, hr⟩ := (S.accepts x a c σ).mp hs
    obtain ⟨he', hr'⟩ := (S.accepts x a d τ).mp ht
    exact two.valid x a σ τ (fun h => ne (he.symm.trans (h.trans he'))) hr hr'

/-- Build a transcript from the public part of the hint and the backend's
packaging algorithm, which must also define its action on a missing isogeny. -/
def simulator (body : S.Key → G.Hint → PMF S.Body) : S.protocol.Simulator G.Hint :=
  fun x h => (body x h).map fun r => (h.2.1, h.1, S.pack h.1 r)

end Geometry
end
end SQIsign
