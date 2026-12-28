module

public import Foundation.Crypto.Semantics.Security.Category
public import Foundation.Notions.PKE.INDCCA2.FromINDCPA

/-!
# Pulling security back to IND-CPA

In the category of security problems, the CPA embedding has identity loss and preserves
the chosen class by pullback. Both quantitative and asymptotic guarantees follow from
the category's general rules for reindexing predicates.
-/

@[expose] public section

namespace INDCCA2

open CategoryTheory CryptoLogic Foundation.Probability
open scoped ENNReal

variable (C : AdversaryClass INDCCA2)

/-- The zero-query embedding as an arrow between security problems. -/
noncomputable def cpaArrow :
    (⟨INDCPA ProbComp concreteINDCPASemantics, cpaClass C⟩ : Problem) ⟶
      (⟨INDCCA2, C⟩ : Problem) :=
  ⟨cpaReduction, ⟨fun _ _ ha => ha⟩, AdvantageBound.id_preservesNegligible⟩

variable {F : Nat → PKE ProbComp}

/-- Pull back IND-CCA2 security to the corresponding CPA adversaries. -/
theorem cpa_secure (h : SecureOnWithin INDCCA2 C F) :
    SecureOnWithin (INDCPA ProbComp concreteINDCPASemantics) (cpaClass C) F :=
  Problem.secure_pull (cpaArrow C) F h

/-- The same arrow transports a numerical bound without changing it. -/
theorem cpa_bounded {ε : Nat → ℝ≥0∞} (h : BoundedByOnWithin INDCCA2 C F ε) :
    BoundedByOnWithin (INDCPA ProbComp concreteINDCPASemantics) (cpaClass C) F ε :=
  Problem.bounded_pull (cpaArrow C) ε F h

end INDCCA2
