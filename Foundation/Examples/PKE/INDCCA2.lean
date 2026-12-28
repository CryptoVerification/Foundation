module

public import Foundation.Examples.PKE.INDCPAConcrete
public import Foundation.Notions.PKE.INDCCA2.Goal

/-!
# Exercising both phases of the IND-CCA2 game

The existing Boolean test scheme returns its input. The checks cover pre-challenge access,
post-challenge rejection, the fallback request selected by that rejection and exact budgets.
-/

@[expose] public section

namespace ConcreteINDCCA2Examples

open Foundation.Probability ConcreteINDCPAExamples

/-- Remember the first answer. After a rejection, request the other Boolean ciphertext.
Flip the final answer if any of the three checks failed. -/
noncomputable def bothPhases : INDCCA2Adversary leakyScheme where
  State := Option Bool
  choose _ := do
    let saved ← Query.request false
    pure (false, true, saved)
  guess saved challenge := do
    let replay ← Query.request challenge
    let other ← Query.request (replay.getD (!challenge))
    pure (if saved == some false && replay.isNone && other == some (!challenge)
      then challenge else !challenge)

example : bothPhases.Bounded 1 2 := by
  simp [bothPhases, INDCCA2Adversary.Bounded, Query.request, Bind.bind, Query.bind,
    Pure.pure, Query.Bounded]

example : ¬ bothPhases.Bounded 1 1 := by
  simp [bothPhases, INDCCA2Adversary.Bounded, leakyScheme, Query.request, Bind.bind, Query.bind,
    Pure.pure, Query.Bounded]

/-- The first phase may query false even when the later challenge turns out to be false. -/
theorem first_phase : (bothPhases.choose ()).run (leakyScheme.decrypt ()) =
    PMF.pure (false, true, some false) := by
  simp [bothPhases, leakyScheme, PMF.pure_map]

/-- The next request depends on the rejection of the first one. -/
theorem second_phase (ct : Bool) :
    (bothPhases.guess (some false) ct).run (INDCCA2.afterChallenge leakyScheme () ct) =
      PMF.pure ct := by
  cases ct <;> simp [bothPhases, leakyScheme, INDCCA2.afterChallenge, PMF.pure_map]

/-- The full game detects any change to either phase of the test. -/
theorem both_phases_win :
    INDCCA2.experiment leakyScheme bothPhases = PMF.pure true := by
  have keygen : leakyScheme.keygen = PMF.pure ((), ()) := rfl
  rw [INDCCA2.experiment, keygen]
  simp only [PMF.pure_bind]
  erw [first_phase, PMF.pure_bind]
  refine (congrArg (PMF.bind sampleBit) ?_).trans (PMF.bind_const _ _)
  funext bit
  cases bit <;> erw [second_phase, PMF.pure_bind] <;> rfl

example : INDCCA2.advantage leakyScheme bothPhases = 1 / 2 := by
  simp [INDCCA2.advantage, INDCCA2.successProb, both_phases_win, eventProb_pure,
    guessingAdvantage, probabilityGap]

end ConcreteINDCCA2Examples
