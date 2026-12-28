module

public import Foundation.CHK.Games
public import Foundation.CHK.Signature

/-!
# Concrete IND-CCA2 security of CHK encryption

The two reductions and the intermediate games are explicit. The sole additive error is the
probability that the strong one-time adversary returns a valid fresh pair. Its first-phase and
second-phase successes are disjoint, so there is no extra factor for guessing the phase.
-/

public section

namespace CHK

open Foundation.Probability
open scoped ENNReal

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)
    (A : INDCCA2Adversary (scheme S I))

/-- For each fixed pair of key draws the one-time game covers the entire policy change. -/
theorem trial_gap (keys : S.PublicKey × S.SecretKey) (setup : I.PublicKey × I.MasterKey) :
    probabilityGap (winProb (real S I A keys setup)) (winProb (ideal S I A keys setup)) ≤
      winProb (monitored S I A keys setup) := by
  unfold real ideal trial monitored
  refine Query.gap_le_monitor (A.choose setup.1) _ _ _ _ _ _
    (before_agree S I setup.2 keys.1) ?_ ?_
  · intro q w h
    simp only [firstCost, attempt, PMF.pure_bind, OneTime.evaluate, flag_accepts S h]
  · intro choice
    rw [firstCost_continue S I A keys setup choice]
    refine winProb_gap_bind sampleBit _ _ _ fun bit => ?_
    refine winProb_gap_bind _ _ _ _ fun ct => ?_
    refine winProb_gap_bind _ _ _ _ fun sig => ?_
    refine Query.gap_le_monitor (A.guess choice.2.2 (keys.1, ct, sig)) _ _ _ _ _ _
      (after_agree S I setup.2 keys.1 (ct, sig)) ?_ ?_
    · intro q w h
      simp only [secondCost, candidate, OneTime.finish, flag_accepts S h]
    · intro guess
      simp

/-- The change in the probability of a correct guess is paid by one strong one-time game. -/
theorem success_gap :
    probabilityGap (INDCCA2.successProb (scheme S I) A) (winProb (I.experiment (toIBE S I A))) ≤
      OneTime.successProb S (toOneTime S I A) := by
  rw [INDCCA2.successProb, experiment_real, experiment_ideal, OneTime.successProb,
    experiment_monitored]
  exact winProb_gap_bind S.keygen _ _ _ fun keys =>
    winProb_gap_bind I.setup _ _ _ (trial_gap S I A keys)

/-- CHK security with the convention that guessing advantage is distance from one half. -/
theorem advantage_le :
    INDCCA2.advantage (scheme S I) A ≤
      I.advantage (toIBE S I A) + OneTime.successProb S (toOneTime S I A) := by
  rw [add_comm]
  exact (probabilityGap.triangle _ (winProb (I.experiment (toIBE S I A))) _).trans
    (add_le_add (success_gap S I A) le_rfl)

/-- Concrete IND-CCA2 bound with separate phase budgets. Only IBE extraction requests
consume the budgets. The signature game permits at most one signing query by construction. -/
theorem bounded {before after : Nat} {ε δ : ℝ≥0∞} (ha : A.Bounded before after)
    (hi : ∀ B : I.Adversary, B.Bounded before after → I.advantage B ≤ ε)
    (hs : ∀ B : OneTime.Adversary S, OneTime.successProb S B ≤ δ) :
    INDCCA2.advantage (scheme S I) A ≤ ε + δ :=
  (advantage_le S I A).trans (add_le_add (hi _ (toIBE_bounded S I A ha)) (hs _))

end CHK
