module

public import Foundation.Isogeny.SQIsign.Challenge
public import Foundation.Isogeny.SQIsign.Packaging
public import Foundation.Isogeny.SQIsign.Parameters
public import Foundation.SQIsign.Game

/-!
# Connecting the arithmetic to the transmitted SQIsign game

The verification backend needs a splitting theorem for a geometric product
quotient with a specified kernel. The response sampler instead supplies the
four individual isogenies and the local basis-change equations. Composition,
the entire kernel calculation and the effect of normalization are derived.
-/

@[expose] public section

namespace SQIsign

open Kani FiatShamir
noncomputable section

/-- Geometric realization of a typed SQIsign suite. -/
structure Arithmetic (S : Suite) where
  /-- Geometric points of normalized models. -/
  D : SIDH.Geometry
  /-- Identification of public curves with geometric models. -/
  model : S.Curve ↪ D.Curve
  /-- Individual public two-isogenies. -/
  chain : D.Backend
  /-- Public basis obtained from the key hint. -/
  basis : ∀ x : S.Key, SIDH.Basis (D.Point (model x.1)) (2 ^ (S.params.bits + 2))
  /-- Link the public verification computation to the derived chain. -/
  quotient : ∀ x c, model (S.quotient x c) = (Challenge.chain chain (basis x) c).target
  /-- Response bases obtained from hints. -/
  read : ∀ x, S.BasisHint → D.Point (model x) × D.Point (model x)
  /-- Product computation on two reconstructed bases. -/
  split : ∀ x y, (D.Point (model x) × D.Point (model x)) →
    (D.Point (model y) × D.Point (model y)) → Option S.Curve
  /-- Interpret the exact matrix and hints read by Algorithm 3.24. -/
  implementation : ∀ x (r : S.Body), S.kani x r =
    split x r.aux (act (read x r.challengeHint) r.matrix) (read r.aux r.auxHint)
  /-- Simultaneous negation leaves all three x-coordinates unchanged. -/
  unsigned : ∀ x y U V, split x y (-U) V = split x y U V
  /-- Relation selecting genuine geometric isogenies with their degrees. -/
  edge : ∀ {x y : S.Curve} {d}, Edge (D.Point (model x)) (D.Point (model y)) d → Prop

namespace Arithmetic

variable {S : Suite} (R : Arithmetic S)

/-- Geometric point group at a curve in the suite. -/
abbrev Points (x : S.Curve) := R.D.Point (R.model x)

/-- Remaining geometric requirement on the product quotient. It only mentions
the test kernel and public curves, without any signing data or bit matrices. -/
def Splitting : Prop :=
  ∀ (x a y t : S.Curve) (q d : Nat)
    (K : Diamond (R.Points x) (R.Points a) (R.Points y) (R.Points t) q d),
    R.edge K.φ → R.edge K.ψ → R.edge K.α → R.edge K.β →
    Odd q → q < 2 ^ (S.params.exponent - 1) → q + d = 2 ^ S.params.exponent →
    ∀ U V, Presents K.verify U V → R.split x y U V = some a

/-- The sampler must realize an actual geometric diagram and two matrix equations.
This certificate contains no test of the recovered or accepted result. -/
structure Response (x a : S.Curve) (r : S.Body) where
  /-- Hidden complementary factor. -/
  other : S.Curve
  /-- Odd response degree. -/
  q : Nat
  /-- Complementary degree. -/
  d : Nat
  /-- Four maps and the commuting square. -/
  K : Diamond (R.Points x) (R.Points a) (R.Points r.aux) (R.Points other) q d
  /-- Geometric first edge. -/
  first : R.edge K.φ
  /-- Geometric second edge. -/
  second : R.edge K.ψ
  /-- Geometric third edge. -/
  third : R.edge K.α
  /-- Geometric fourth edge. -/
  fourth : R.edge K.β
  /-- Oddness of the sampled norm. -/
  odd : Odd q
  /-- The short response determines the first factor. -/
  short : q < 2 ^ (S.params.exponent - 1)
  /-- Total degree constraint. -/
  sum : q + d = 2 ^ S.params.exponent
  /-- Coordinates of the transmitted matrix before normalization. -/
  pack : Packing K S.params.exponent (R.read x r.challengeHint)
    (R.read r.aux r.auxHint) r.matrix

theorem exponent_pos {q e : Nat} (odd : Odd q) (short : q < 2 ^ (e - 1)) : 0 < e := by
  by_contra h
  rw [show e = 0 by omega] at short
  simp at short
  obtain ⟨m, hm⟩ := odd
  omega

theorem recover (split : R.Splitting) (x a : S.Curve) (r : S.Body)
    (proof : R.Response x a r) (c : S.Challenge) :
    S.kani x (S.pack c r).2 = some a := by
  rw [R.implementation]
  have ok := split x a r.aux proof.other proof.q proof.d proof.K proof.first
    proof.second proof.third proof.fourth proof.odd proof.short proof.sum
  have positive := exponent_pos proof.odd proof.short
  rcases proof.pack.normalized positive proof.sum proof.odd with h | h
  · exact ok _ _ h
  · exact (R.unsigned _ _ _ _).symm.trans (ok _ _ h)

/-- Local arithmetic facts needed on the support of the honest random choices. -/
def Generates : Prop :=
  ∀ k ∈ S.keygen.support, ∀ a ∈ (S.commit k.1 k.2).support, ∀ c,
    ∀ r ∈ (S.respond a.2 c).support, Nonempty (R.Response (S.quotient k.1 c) a.1 r)

theorem correct (split : R.Splitting) (sample : R.Generates) : S.Correct := by
  intro k hk a ha c r hr
  obtain ⟨h⟩ := sample k hk a ha c r hr
  exact R.recover split _ _ _ h c

/-- The resulting probability of honest acceptance is exactly one. -/
theorem sign_correct (split : R.Splitting) (sample : R.Generates)
    (k : S.Key × S.Secret) (hk : k ∈ S.keygen.support) {M : Type} (m : M)
    (hash : S.Curve × M → S.Challenge) :
    ((S.sign k.1 k.2 m >>= S.verify k.1 m).run hash) = PMF.pure true :=
  S.sign_correct (R.correct split sample) k hk m hash

end Arithmetic
end
end SQIsign
