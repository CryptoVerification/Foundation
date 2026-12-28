module

public import Foundation.CHK.Security
public import Foundation.Crypto.Semantics.Security.Asymptotic

/-!
# Security of CHK families

The two reductions act on the same source family. The indexed predicate calculus transports
both numerical bounds and negligibility along these maps. Time restrictions remain explicit
in the choice of admissible classes.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

namespace CHK

variable (S : Nat → SignatureScheme ProbComp)
    (I : ∀ n, IBE (S n).PublicKey (S n).Message)

/-- The family of public-key schemes constructed at each parameter. -/
noncomputable def family : InstanceFamily INDCCA2 := fun n => scheme (S n) (I n)

/-- Selective-ID security with the signature family's verification keys and messages. -/
noncomputable abbrev selective :=
  IBE.selective (fun n => (S n).PublicKey) (fun n => (S n).Message)

/-- Family map to the selective-ID game. -/
noncomputable def ibeFamily (A : AdversaryFamily INDCCA2 (family S I)) :
    AdversaryFamily (selective S) I :=
  fun n => toIBE (S n) (I n) (A n)

/-- Family map to the one-time game. -/
noncomputable def signatureFamily (A : AdversaryFamily INDCCA2 (family S I)) :
    AdversaryFamily OneTime.strong S :=
  fun n => toOneTime (S n) (I n) (A n)

/-- Resource obligations for the two concrete translations. These contain no advantage bounds. -/
structure Preserves (C : AdversaryClass INDCCA2) (D : AdversaryClass (selective S))
    (E : AdversaryClass OneTime.strong) : Prop where
  /-- The translated extraction program belongs to the chosen IBE class. -/
  ibe : ∀ A, C.admissible (family S I) A → D.admissible I (ibeFamily S I A)
  /-- The one-time strategy belongs to the chosen signature class. -/
  signature : ∀ A, C.admissible (family S I) A → E.admissible S (signatureFamily S I A)

variable {C : AdversaryClass INDCCA2} {D : AdversaryClass (selective S)}
    {E : AdversaryClass OneTime.strong}

variable {S I} in
/-- Add separate query caps to any certified pair of resource translations. The signature
class needs no change, since its syntax already limits signing to one request. -/
theorem Preserves.withQueries (h : Preserves S I C D E) (before after : Nat → Nat) :
    Preserves S I (C.inter (INDCCA2.queryClass before after))
      (D.inter (IBE.queryClass before after)) E where
  ibe A ha := ⟨h.ibe A ha.1, fun n => toIBE_bounded (S n) (I n) (A n) (ha.2 n)⟩
  signature A ha := h.signature A ha.1

/-- Concrete security on a family, with the two premise bounds added at each parameter. -/
theorem boundedOn {ε δ : Nat → ℝ≥0∞} (h : Preserves S I C D E)
    (hi : BoundedByOnWithin (selective S) D I ε)
    (hs : BoundedByOnWithin OneTime.strong E S δ) :
    BoundedByOnWithin INDCCA2 C (family S I) (fun n => ε n + δ n) :=
  AdversaryClass.transport₂ (C := C) (D := D) (E := E)
    (p := fun a => ∀ n, a n ≤ ε n + δ n)
    (q := fun a => ∀ n, a n ≤ ε n) (r := fun a => ∀ n, a n ≤ δ n)
    (ibeFamily S I) (signatureFamily S I) h.ibe h.signature
    (fun A l r n => (advantage_le (S n) (I n) (A n)).trans (add_le_add (l n) (r n))) hi hs

/-- Selective-ID security and strong one-time unforgeability imply adaptive CCA2 security
for every source class whose translations satisfy the two resource conditions. -/
theorem secure (h : Preserves S I C D E) (hi : SecureOnWithin (selective S) D I)
    (hs : SecureOnWithin OneTime.strong E S) :
    SecureOnWithin INDCCA2 C (family S I) :=
  AdversaryClass.transport₂ (C := C) (D := D) (E := E)
    (p := Negligible) (q := Negligible) (r := Negligible)
    (ibeFamily S I) (signatureFamily S I) h.ibe h.signature
    (fun A l r => Negligible.mono (fun n => advantage_le (S n) (I n) (A n)) (l.add r)) hi hs

end CHK
