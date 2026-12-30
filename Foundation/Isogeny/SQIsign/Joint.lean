module

public import Foundation.Isogeny.SQIsign.Canonical
public import Foundation.Isogeny.SQIsign.Signer

/-!
# Joint sampling before normalization

The auxiliary and challenge hints are visible. Conditional on those
fields and a common response diagram, hidden commitment bases and both
signs in the two basis changes are immaterial.
-/

@[expose] public section

namespace SQIsign.Arithmetic

open Kani Foundation.Probability
open scoped ENNReal Classical
noncomputable section

variable {S : Suite} (R : Arithmetic S)

/-- Agreement of the geometric inputs to packaging. The matrices may
differ, and no equality of output signatures is required here. -/
def Common (x a : S.Curve) (r s : S.Body) : Prop :=
  ∃ (y t : S.Curve) (hy hx : S.BasisHint) (q d : Nat)
    (K : Diamond (R.Points x) (R.Points a) (R.Points y) (R.Points t) q d)
    (X : SIDH.Basis (R.Points x) (2 ^ (S.params.exponent + 2)))
    (m n : Matrix (S.params.exponent + 2)),
    r = ⟨y,m,hy,hx⟩ ∧ s = ⟨y,n,hy,hx⟩ ∧ R.read x hx = (X.p,X.q) ∧
    Odd q ∧ q < 2 ^ (S.params.exponent - 1) ∧ q + d = 2 ^ S.params.exponent ∧
    Nonempty (Packing K S.params.exponent (X.p,X.q) (R.read y hy) m) ∧
    Nonempty (Packing K S.params.exponent (X.p,X.q) (R.read y hy) n)

variable {R} {G : Geometry S} {body : S.Key → G.Hint → PMF S.Body}
    {μ : PMF S.Curve} {ε : ℝ≥0∞}

theorem Common.packed {x a : S.Curve} {r s : S.Body} (h : R.Common x a r s)
    (c : S.Challenge) : S.pack c r = S.pack c s := by
  obtain ⟨y,t,hy,hx,q,d,K,X,m,n,rfl,rfl,_,odd,short,sum,⟨P⟩,⟨Q⟩⟩ := h
  simp only [Suite.pack, Packing.canonical X P Q sum odd (exponent_pos odd short)]

/-- Joint law of the two raw payloads before normalization. This includes
the fallback sampler when the hint has no response isogeny. -/
structure Joint (R : Arithmetic S) (G : Geometry S) (body : S.Key → G.Hint → PMF S.Body)
    (μ : PMF S.Curve) (ε : ℝ≥0∞) where
  state : S.Key → S.Secret → S.Curve → PMF S.State
  law : ∀ k ∈ S.keygen.support, S.commit k.1 k.2 =
    μ.bind fun b => (state k.1 k.2 b).map (fun s => (b,s))
  raw : ∀ k ∈ S.keygen.support, ∀ b ∈ μ.support, ∀ c,
    ∃ joint : PMF (S.Body × S.Body),
    joint.map Prod.fst = ((state k.1 k.2 b).bind fun s => S.respond s c) ∧
    joint.map Prod.snd = (G.complete k.1 c b).bind (body k.1) ∧
    eventProb joint (fun z => ¬ R.Common (S.quotient k.1 c) b z.1 z.2) ≤ ε

/-- The remaining probability cost is the mass off the common diagrams. -/
def Joint.correspondence (J : R.Joint G body μ ε) : G.Correspondence body μ ε where
  state := J.state
  law := J.law
  response := by
    intro k hk b hb c
    obtain ⟨joint,left,right,bound⟩ := J.raw k hk b hb c
    refine ⟨joint.map (fun z => (S.pack c z.1,S.pack c z.2)), ?_, ?_, ?_⟩
    · have h := congrArg (fun ν : PMF S.Body => ν.map (S.pack c)) left
      simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def] using h
    · have h := congrArg (fun ν : PMF S.Body => ν.map (S.pack c)) right
      simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, Geometry.reply] using h
    · rw [eventProb_map]
      exact (eventProb_mono _ fun z ne common => ne (common.packed c)).trans bound

end
end SQIsign.Arithmetic
