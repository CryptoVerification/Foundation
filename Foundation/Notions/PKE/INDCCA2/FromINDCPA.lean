module

public import Foundation.Crypto.Core.Relation.ReducesTo
public import Foundation.Crypto.Core.SecurityBound
public import Foundation.Notions.PKE.INDCCA2.Goal
public import Foundation.Notions.PKE.INDCPA.Concrete

/-!
# IND-CPA is the zero-query fragment of IND-CCA2

The two translations preserve the entire distribution of the game result. In particular, the
ordinary security implication follows with identity loss and the same scheme family.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

variable {S : PKE ProbComp}

namespace INDCPAAdversary

/-- Run the two stages as private draws. -/
def toCCA2 (A : INDCPAAdversary ProbComp S) : INDCCA2Adversary S where
  State := A.State
  choose pk := .sample (A.choose pk)
  guess s ct := .sample (A.guess s ct)

theorem toCCA2_bounded (A : INDCPAAdversary ProbComp S) :
    A.toCCA2.Bounded 0 0 := by
  simp [INDCCA2Adversary.Bounded, toCCA2]

@[simp] theorem experiment_toCCA2 (A : INDCPAAdversary ProbComp S) :
    INDCCA2.experiment S A.toCCA2 = indCPAExperiment S A := by
  simp only [INDCCA2.experiment, toCCA2, Query.run_sample, indCPAExperiment]

@[simp] theorem advantage_toCCA2 (A : INDCPAAdversary ProbComp S) :
    INDCCA2.advantage S A.toCCA2 = indCPAAdvantage S A := by
  simp [INDCCA2.advantage, INDCCA2.successProb, indCPAAdvantage, indCPASuccessProb]

end INDCPAAdversary

namespace INDCCA2Adversary

/-- Evaluate both stages locally, returning rejection for every request. -/
noncomputable def toCPA (A : INDCCA2Adversary S) : INDCPAAdversary ProbComp S where
  State := A.State
  choose pk := (A.choose pk).run fun _ => none
  guess s ct := (A.guess s ct).run fun _ => none

/-- The reverse translation is exact when neither stage makes requests. -/
theorem experiment_toCPA {A : INDCCA2Adversary S} (h : A.Bounded 0 0) :
    indCPAExperiment S A.toCPA = INDCCA2.experiment S A := by
  have pre (pk : S.PublicKey) (sk : S.SecretKey) :=
    (h.1 pk).run_eq (S.decrypt sk) (fun _ => none)
  have post (s : A.State) (sk : S.SecretKey) (ct : S.Ciphertext) :=
    (h.2 s ct).run_eq (INDCCA2.afterChallenge S sk ct) (fun _ => none)
  simp only [INDCCA2.experiment, indCPAExperiment, toCPA, pre, post]

theorem advantage_toCPA {A : INDCCA2Adversary S} (h : A.Bounded 0 0) :
    indCPAAdvantage S A.toCPA = INDCCA2.advantage S A := by
  rw [indCPAAdvantage, indCPASuccessProb, experiment_toCPA h]
  rfl

end INDCCA2Adversary

namespace INDCCA2

/-- A fixed numerical bound holds in the two zero-query formulations simultaneously. -/
theorem zero_queries_iff (S : PKE ProbComp) (ε : ℝ≥0∞) :
    (∀ A : INDCCA2Adversary S, A.Bounded 0 0 → advantage S A ≤ ε) ↔
      ∀ A : INDCPAAdversary ProbComp S, indCPAAdvantage S A ≤ ε := by
  constructor
  · intro h A
    simpa using h A.toCCA2 A.toCCA2_bounded
  · intro h A ha
    rw [← INDCCA2Adversary.advantage_toCPA ha]
    exact h A.toCPA

/-- A lossless reduction from IND-CPA to IND-CCA2 for every probabilistic PKE. -/
noncomputable def cpaReduction : Reduction (INDCPA ProbComp concreteINDCPASemantics) INDCCA2 where
  mapInstance S := S
  reduce _ A := A.toCCA2
  loss := AdvantageBound.id
  advantage_le := by
    intro _ S A
    exact le_of_eq (INDCPAAdversary.advantage_toCCA2 A).symm

/-- Pull a class back along the zero-query embedding. -/
noncomputable def cpaClass (C : AdversaryClass INDCCA2) :
    AdversaryClass (INDCPA ProbComp concreteINDCPASemantics) where
  admissible F A := C.admissible F (fun n => INDCPAAdversary.toCCA2 (A n))

/-- Every CPA family meets any pair of decryption budgets after embedding. -/
theorem admissible_cpa (before after : Nat → Nat) (F : Nat → PKE ProbComp)
    (A : ∀ n, INDCPAAdversary ProbComp (F n)) :
    (cpaClass (queryClass before after)).admissible F A := by
  intro n
  simp [INDCCA2Adversary.Bounded, INDCPAAdversary.toCCA2]

/-- Existence of a reduction without specifying any experiment compatibility law. -/
theorem cpa_reducesTo : ReducesTo (INDCPA ProbComp concreteINDCPASemantics) INDCCA2 :=
  ⟨cpaReduction⟩

/-- An IND-CCA2 bound applies unchanged to IND-CPA on the same family. -/
theorem cpa_of_cca2 {F : Nat → PKE ProbComp} {ε : Nat → ℝ≥0∞}
    (h : BoundedByOn INDCCA2 F ε) :
    BoundedByOn (INDCPA ProbComp concreteINDCPASemantics) F ε :=
  cpaReduction.boundedByOn F h

end INDCCA2
