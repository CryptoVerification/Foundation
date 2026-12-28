module

public import Foundation.Crypto.Semantics.Security.Category

/-!
# Semantic transformations of adversary families

Transport of admissibility, security and advantage bounds along a pair of adversary maps. These
lemmas apply before choosing a machine or encoding.
-/

@[expose] public section

namespace CryptoLogic

universe u

/-- An adversary transformation without a single-target advantage inequality. -/
structure AdversaryTransform (P Q : CryptoGoal.{u}) where
  /-- Translate a public instance without changing its security parameter. -/
  mapInstance : ∀ {n}, P.Instance n → Q.Instance n
  /-- Translate an adversary for the source instance to one for its image. -/
  reduce : ∀ {n} (I : P.Instance n), P.Adversary n I → Q.Adversary n (mapInstance I)

namespace AdversaryTransform

/-- Apply the transformation's instance map at each security parameter. -/
abbrev mapFamily {P Q} (t : AdversaryTransform P Q) (F : InstanceFamily P) : InstanceFamily Q :=
  fun n => t.mapInstance (F n)

/-- Transform the adversary at each parameter for the corresponding mapped instance. -/
def mapAdversaryFamily {P Q} (t : AdversaryTransform P Q) (F : InstanceFamily P)
    (A : AdversaryFamily P F) : AdversaryFamily Q (t.mapFamily F) :=
  fun n => t.reduce (F n) (A n)

section Branching

open scoped ENNReal

variable {P Q R : CryptoGoal.{u}} (l : AdversaryTransform P Q) (r : AdversaryTransform P R)
    {C : AdversaryClass P} {D : AdversaryClass Q} {E : AdversaryClass R}
    (F : InstanceFamily P) (L M : AdvantageBound)
    (left : ∀ A, C.admissible F A → D.admissible (l.mapFamily F) (l.mapAdversaryFamily F A))
    (right : ∀ A, C.admissible F A → E.admissible (r.mapFamily F) (r.mapAdversaryFamily F A))
    (bound : ∀ A n, advantageProfile P F A n ≤
      L.eval n (advantageProfile Q (l.mapFamily F) (l.mapAdversaryFamily F A) n) +
      M.eval n (advantageProfile R (r.mapFamily F) (r.mapAdversaryFamily F A) n))

include left right bound

/-- The same predicate substitution for native and heterogeneous machines. -/
theorem secure₂ (hL : L.PreservesNegligible) (hM : M.PreservesNegligible)
    (hQ : SecureOnWithin Q D (l.mapFamily F)) (hR : SecureOnWithin R E (r.mapFamily F)) :
    SecureOnWithin P C F :=
  AdversaryClass.transport₂ (C := C) (D := D) (E := E)
    (p := Negligible) (q := Negligible) (r := Negligible)
    (l.mapAdversaryFamily F) (r.mapAdversaryFamily F) left right
    (fun A h k => Negligible.mono (bound A) ((hL _ h).add (hM _ k))) hQ hR

theorem bounded₂ {ε δ}
    (hQ : BoundedByOnWithin Q D (l.mapFamily F) ε)
    (hR : BoundedByOnWithin R E (r.mapFamily F) δ) :
    BoundedByOnWithin P C F (fun n => L.eval n (ε n) + M.eval n (δ n)) :=
  AdversaryClass.transport₂ (C := C) (D := D) (E := E)
    (p := fun a => ∀ n, a n ≤ L.eval n (ε n) + M.eval n (δ n))
    (q := fun a => ∀ n, a n ≤ ε n) (r := fun a => ∀ n, a n ≤ δ n)
    (l.mapAdversaryFamily F) (r.mapAdversaryFamily F) left right
    (fun A h k n => (bound A n).trans (add_le_add (L.monotone n (h n)) (M.monotone n (k n))))
    hQ hR

end Branching

end AdversaryTransform

end CryptoLogic
