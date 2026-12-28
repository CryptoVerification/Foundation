module

public import Foundation.Crypto.Semantics.Asymptotic.AdvantageBound
public import Foundation.Crypto.Semantics.Resource.Reduction
public import Foundation.Examples.ElGamal.Relation
public import Foundation.Examples.PKE.Relation
public import Foundation.Examples.Relations
public import Foundation.Examples.Signature.Relation

/-!
# Resource usage in a reduction
-/

@[expose] public section

open scoped ENNReal

namespace Foundation.Examples.ReductionResources

def R : Reduction Foundation.Examples.Relations.A
    Foundation.Examples.Relations.B := Foundation.Examples.Relations.R₁

def F : InstanceFamily Foundation.Examples.Relations.A :=
  Foundation.Examples.Relations.FA

def attack : AdversaryFamily Foundation.Examples.Relations.A F :=
  fun _ => true

def transformedAttack : AdversaryFamily
    Foundation.Examples.Relations.B (R.mapFamily F) :=
  R.mapAdversaryFamily F attack

example (n : Nat) :
    advantageProfile Foundation.Examples.Relations.A F attack n ≤
      R.loss.eval n
        (advantageProfile Foundation.Examples.Relations.B
          (R.mapFamily F) transformedAttack n) :=
  R.advantageProfile_le F attack n

def sourceClass : AdversaryClass Foundation.Examples.Relations.A :=
  AdversaryClass.all _

def targetClass : AdversaryClass Foundation.Examples.Relations.B :=
  AdversaryClass.all _

theorem preservesDummyAdmissibility :
    R.PreservesAdmissibility sourceClass targetClass :=
  R.preservesAdmissibility_allTarget sourceClass

example : targetClass.admissible (R.mapFamily F) transformedAttack :=
  preservesDummyAdmissibility.preserves F attack trivial

example : AdvantageBound.id.PreservesNegligible :=
  AdvantageBound.id_preservesNegligible

example : (AdvantageBound.id.comp AdvantageBound.id).PreservesNegligible :=
  AdvantageBound.comp_preservesNegligible _ _
    AdvantageBound.id_preservesNegligible
    AdvantageBound.id_preservesNegligible

/-- Existing cryptographic reductions have identity advantage loss. These
checks make no claim about preservation of their adversary classes. -/
example : INDCCA2.cpaReduction.loss.PreservesNegligible :=
  AdvantageBound.id_preservesNegligible

/-- Embedding a CPA adversary is compatible with every choice of decryption budgets. -/
example (before after : Nat → Nat) :
    INDCCA2.cpaReduction.PreservesAdmissibility (AdversaryClass.all _)
      (INDCCA2.queryClass before after) :=
  ⟨fun family A _ => INDCCA2.admissible_cpa before after family A⟩

example : Foundation.Notions.Signature.RelationExamples.dummyReduction.loss.PreservesNegligible :=
  AdvantageBound.id_preservesNegligible

example : Foundation.Examples.ElGamal.Relations.R.loss.PreservesNegligible :=
  AdvantageBound.id_preservesNegligible

end Foundation.Examples.ReductionResources
