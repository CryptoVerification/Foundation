module

public import Foundation.Examples.PKE.INDCCA2
public import Foundation.Notions.PKE.INDCCA2.FromINDCPA

/-!
# Transport between concrete encryption games

The embedding preserves the game on the existing Boolean example, and the reduction
transports arbitrary family bounds with no change in the scheme or the bound.
-/

public section

namespace ConcreteINDCCA2Examples

open Foundation.Probability ConcreteINDCPAExamples
open scoped ENNReal

example : INDCCA2.experiment leakyScheme leakyAdversary.toCCA2 = PMF.pure true := by
  rw [INDCPAAdversary.experiment_toCCA2, indCPAExperiment]
  simp [leakyScheme, leakyAdversary]

example : leakyAdversary.toCCA2.Bounded 0 0 :=
  leakyAdversary.toCCA2_bounded

example (F : Nat → PKE ProbComp) : INDCCA2.cpaReduction.mapFamily F = F := rfl

example (F : Nat → PKE ProbComp) (ε : Nat → ℝ≥0∞) (h : BoundedByOn INDCCA2 F ε) :
    BoundedByOn (INDCPA ProbComp concreteINDCPASemantics) F ε :=
  INDCCA2.cpa_of_cca2 h

example {S : PKE ProbComp} (A : INDCCA2Adversary S) (h : A.Bounded 0 0) :
    INDCCA2.experiment S A.toCPA.toCCA2 = INDCCA2.experiment S A := by
  rw [INDCPAAdversary.experiment_toCCA2, INDCCA2Adversary.experiment_toCPA h]

end ConcreteINDCCA2Examples
