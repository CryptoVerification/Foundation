module

public import Foundation.Crypto.Semantics.Asymptotic.AdvantageBound
public import Foundation.Crypto.Semantics.Resource.Reduction
public import Foundation.Crypto.Semantics.Security.Asymptotic

/-!
# Transport of security along reductions

Transfer a quantitative or asymptotic security statement using bounds on advantage and
preservation of admissibility.
-/

public section

universe u v

namespace Reduction

/-- A reduction from `P` to `Q` transports asymptotic security from `Q` to
`P`, provided the transformed adversary family remains admissible and the
advantage loss preserves negligibility. -/
theorem secureOnWithin {P : CryptoGoal.{u}} {Q : CryptoGoal.{v}}
    (R : Reduction P Q) (CP : AdversaryClass P)
    (CQ : AdversaryClass Q) (F : InstanceFamily P)
    (hAdm : R.PreservesAdmissibility CP CQ)
    (hLoss : R.loss.PreservesNegligible)
    (hSecure : SecureOnWithin Q CQ (R.mapFamily F)) :
    SecureOnWithin P CP F :=
  AdversaryClass.transport (C := CP) (D := CQ) (p := Negligible) (q := Negligible)
    (R.mapAdversaryFamily F) (hAdm.preserves F)
    (fun A h => Negligible.mono (R.advantageProfile_le F A) (hLoss _ h)) hSecure

/-- Concrete security reuses the same substitution with a different
postcondition. There is no negligibility requirement on the loss here. -/
theorem boundedOnWithin {P : CryptoGoal.{u}} {Q : CryptoGoal.{v}}
    (R : Reduction P Q) {CP : AdversaryClass P} {CQ : AdversaryClass Q}
    (F : InstanceFamily P) (hAdm : R.PreservesAdmissibility CP CQ)
    {ε} (h : BoundedByOnWithin Q CQ (R.mapFamily F) ε) :
    BoundedByOnWithin P CP F (fun n => R.loss.eval n (ε n)) :=
  AdversaryClass.transport (C := CP) (D := CQ)
    (p := fun a => ∀ n, a n ≤ R.loss.eval n (ε n)) (q := fun a => ∀ n, a n ≤ ε n)
    (R.mapAdversaryFamily F) (hAdm.preserves F)
    (fun A hA n => (R.advantageProfile_le F A n).trans (R.loss.monotone n (hA n))) h

end Reduction
