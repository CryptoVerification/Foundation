module

public import Foundation.Isogeny.GAHEG.Security
public import Foundation.Isogeny.CSIDH.Game

/-!
# CSIDH-ECIES-KEM and asymptotic IND-CCA

Group elements may have the image distribution of bounded CSIDH vectors.
The search assumption is stated for exactly those two sampling laws.
-/

@[expose] public section

namespace GAHEG

open Isogeny.Hashed Foundation.Probability CSIDH
open scoped ENNReal
noncomputable section

section Walk

variable {G X : Type} [CommGroup G] [MulAction G X] {d m l b : Nat}
    (P : Action G X d)

/-- Direct encapsulation by a signed vector walk on the receiver's public key. -/
def wrap (H : X × X → BitVec b) (pk : X) (r : Secret d l) :=
  (P.key r, H (P.key r, P.walk r pk))

/-- Direct decapsulation by a signed vector walk on the ciphertext. -/
def unwrap (H : X × X → BitVec b) (g : Secret d m) (ct : X) :=
  H (ct, P.walk g ct)

theorem wrap_eq (H : X × X → BitVec b) (pk : X) (r : Secret d l) :
    wrap P H pk r = encaps P.base H pk (classOf P.prime r) := by
  simp [wrap, Action.key, Action.walk_eq, encaps]

theorem unwrap_eq (H : X × X → BitVec b) (g : Secret d m) (ct : X) :
    unwrap P H g ct = decaps H (classOf P.prime g) ct := by
  rw [unwrap, decaps, Action.walk_eq]

theorem agreement (H : X × X → BitVec b) (g : Secret d m) (r : Secret d l) :
    unwrap P H g (wrap P H (P.key g) r).1 = (wrap P H (P.key g) r).2 := by
  rw [unwrap_eq, wrap_eq, Action.key, Action.walk_eq]
  exact correct P.base H _ _

/-- The concrete key distribution, without a uniform class-group approximation. -/
def csidh [Fintype X] {W : Type} [Fintype W] {q : Nat} (m l : Nat)
    (A : Attack X W b q) := game P.base (classes P m) (classes P l) A

end Walk

section Family

variable {G X W : Nat → Type} [∀ n, CommGroup (G n)] [∀ n, MulAction (G n) (X n)]
  [∀ n, Fintype (X n)] [∀ n, Fintype (W n)] {b q : Nat → Nat}
  (base : ∀ n, X n) (keys coins : ∀ n, PMF (G n))

/-- Hardness for an independent class of decision-oracle search experiments. -/
def Strong (admissible : (∀ n, Search (X n)) → Prop) : Prop :=
  ∀ B, admissible B → Negligible (fun n => success (base n) (keys n) (coins n) (B n))

/-- A polynomial query bound and a search-class closure proof suffice.
Uniformity of the local circuits is separate from the coherent query count. -/
theorem secure (A : ∀ n, Attack (X n) (W n) (b n) (q n))
    (poly : PolynomiallyBounded q)
    {admissible : (∀ n, Search (X n)) → Prop}
    (hard : Strong base keys coins admissible)
    (closed : admissible (fun n => measured (A n))) :
    Negligible (fun n => (game (base n) (keys n) (coins n) (A n)).advantage) := by
  apply Isogeny.Hashed.secure (fun n => (game (base n) (keys n) (coins n) (A n)).estimate) poly
  simp_rw [visits]
  exact (hard _ closed).mul_polynomial (poly.add (.const 1))

end Family
end
end GAHEG
