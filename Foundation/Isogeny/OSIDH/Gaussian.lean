module

public import Foundation.Isogeny.OSIDH.Orientation
public import Foundation.Isogeny.OSIDH.Families

/-!
# Specialization at the terminal Gaussian order

An arithmetic realization provides geometric steps on the indicated kernels,
a modular equation for each degree, and regularity of the squares used in the
ladders. The protocol computes using the public modular equations alone.
-/

@[expose] public section

namespace OSIDH.Gaussian

open scoped Classical ENNReal
noncomputable section

variable {f d n : ℕ} [NeZero f] {K E S : Type} [Field K] [MulAction (Group f) E]

/-- A map on points with the prescribed compatibility, kernel and degree. -/
structure Step (s : Prime f) (b : Bool) (X Y : Oriented f K) where
  /-- Map induced by a horizontal isogeny. -/
  map : Points X.model →+ Points Y.model
  /-- Compatibility with the embedded order. -/
  commutes : ∀ a x, map (X.orient a x) = Y.orient a (map x)
  /-- The kernel is exactly the selected eigenspace. -/
  kernel : ∀ x, map x = 0 ↔ X.kernel s b x
  /-- Size of the geometric kernel. -/
  degree : Nat.card map.ker = s.q

/-- Terminal curve data, independently of either party's key. -/
structure Tower (f d : ℕ) [NeZero f] (E K : Type) [Field K] [MulAction (Group f) E] where
  /-- Descending prime. -/
  l : ℕ
  /-- Primality certificate. -/
  prime : l.Prime
  /-- Number of levels above or at the table boundary. -/
  shallow : ℕ
  /-- Number of remaining descending edges. -/
  depth : ℕ
  /-- Conductor of the terminal order. -/
  conductor : f = l ^ (shallow + depth)
  /-- Public terminal oriented vertex. -/
  base : E
  /-- Horizontal primes and signs. -/
  split : Fin d → Prime f
  /-- Degrees identify different coordinates. -/
  distinct : Function.Injective (fun i => (split i).q)
  /-- A geometric representative for each vertex. -/
  curve : E → Oriented f K
  /-- Geometric realization predicate supplied with the elliptic-curve backend. -/
  isogeny : ∀ x y, (Points (curve x).model →+ Points (curve y).model) → Prop
  /-- The horizontal action can be realized by an oriented isogeny. -/
  horizontal : ∀ i b x, ∃ u : Step (split i) b (curve x)
    (curve (direction (split i).forward b • x)),
    isogeny x (direction (split i).forward b • x) u.map
  /-- Modular correspondences indexed by the degree. -/
  equations : Equations d K
  /-- Modular equations vanish on geometric steps of the stated degree. -/
  modular : ∀ i x y m, isogeny x y m → Nat.card m.ker = (split i).q →
    (equations i (curve x).j).IsRoot (curve y).j
  /-- Local linearity condition at transverse horizontal steps. -/
  transverse : ∀ i h, i ≠ h → ∀ b c x, (EuclideanDomain.gcd
    (equations h (curve (direction (split i).forward b • x)).j)
    (equations i (curve (direction (split h).forward c • x)).j)).natDegree = 1

namespace Tower

variable (U : Tower f d E K)

/-- The horizontal modular graph of the actual terminal ideal classes. -/
def graph : Graph (Group f) E K d where
  base := U.base
  prime i := (U.split i).forward
  j x := (U.curve x).j
  equations := U.equations
  edge := by
    intro i b x
    obtain ⟨u, hu⟩ := U.horizontal i b x
    exact U.modular i _ _ _ hu u.degree
  transverse := U.transverse

theorem conjugate (i : Fin d) : U.graph.stride i true = (U.split i).reverse := by
  rw [Prime.inverse]
  rfl

/-- The two degree-q maps have disjoint nonzero kernels. -/
theorem disjoint (i : Fin d) (x y z : E)
    (u : Step (U.split i) false (U.curve x) (U.curve y))
    (v : Step (U.split i) true (U.curve x) (U.curve z))
    (a : Points (U.curve x).model) (hu : u.map a = 0) (hv : v.map a = 0) :
    a = 0 :=
  (U.curve x).separate (U.split i) a ((u.kernel a).mp hu) ((v.kernel a).mp hv)

variable {T : Table S K d} (L : Descent U.graph T U.depth)

/-- Both parties agree using the chains and modular equations. -/
theorem agreement (s t : CSIDH.Secret d n) :
    ∃ j, (T.keygen (L.chain U.base) t).bind (derive T.horizontal s) = some j ∧
      (T.keygen (L.chain U.base) s).bind (derive T.horizontal t) = some j :=
  L.agreement s t

open Foundation.Probability

/-- Passive advantage bound with all horizontal directions included in the view. -/
theorem passive [Fintype E] [Nonempty E] [Fintype (Group f)]
    (regular : Function.Bijective (CSIDH.orbit (Group f) U.base))
    (r : ℕ) (D : View d K → PMF Bool) :
    let δ := ENNReal.ofReal (finiteVariation
      (CSIDH.publicLaw U.base (CSIDH.classes U.graph.action r)) (uniform E))
    L.advantage r D ≤ (δ + δ) + (CSIDH.ddh (Group f) U.base
      (CSIDH.observe (identity E) (U.graph.simulate r D)) + (δ + δ)) :=
  L.variation regular r D

end Tower
end
end OSIDH.Gaussian
