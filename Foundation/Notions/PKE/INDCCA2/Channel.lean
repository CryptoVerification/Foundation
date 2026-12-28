module

public import Foundation.Notions.PKE.INDCCA2.Goal
public import Foundation.Probability.Guessing

/-!
# The IND-CCA2 channel

Fixing the challenge bit defines a stochastic map to the final guess. This separates the
adaptive interaction from the choice of normalization and exposes the categorical criterion
for zero advantage.
-/

@[expose] public section

namespace INDCCA2

open CategoryTheory Foundation.Probability

variable (S : PKE ProbComp) (A : INDCCA2Adversary S)

/-- The left and right worlds of a fixed adversary as a single channel. -/
noncomputable def channel : Stoch.of Bool ⟶ Stoch.of Bool :=
  fun bit =>
    S.keygen.bind fun keys =>
      ((A.choose keys.1).run (S.decrypt keys.2)).bind fun choice =>
        (S.encrypt keys.1 (if bit then choice.2.1 else choice.1)).bind fun ct =>
          (A.guess choice.2.2 ct).run (afterChallenge S keys.2 ct)

/-- The bit can be sampled before the first phase because that phase cannot observe it. -/
theorem experiment_eq_guessGame : experiment S A = Stoch.guessGame (channel S A) := by
  unfold experiment Stoch.guessGame channel
  simp only [PMF.bind_bind]
  rw [PMF.bind_comm sampleBit S.keygen]
  apply congrArg (PMF.bind S.keygen)
  funext keys
  rw [PMF.bind_comm sampleBit ((A.choose keys.1).run (S.decrypt keys.2))]

/-- The left-right distinguishing gap is twice the normalized guessing advantage. -/
theorem two_mul_advantage :
    2 * advantage S A = probabilityGap (channel S A true true) (channel S A false true) := by
  rw [advantage, successProb, experiment_eq_guessGame]
  exact Stoch.two_mul_guessingAdvantage (channel S A)

/-- The maximum normalized advantage in the adaptive game is one half. -/
theorem advantage_le_half : advantage S A ≤ 1 / 2 := by
  rw [advantage, successProb, experiment_eq_guessGame]
  exact Stoch.guessingAdvantage_le_half (channel S A)

/-- For this adversary, advantage is zero precisely when its guess factors through discard. -/
theorem advantage_eq_zero_iff : advantage S A = 0 ↔ InputIndependent (channel S A) := by
  rw [advantage, successProb, experiment_eq_guessGame]
  exact Stoch.guessingAdvantage_eq_zero_iff (channel S A)

/-- Identical challenge laws on reachable first-phase outcomes suffice, even with arbitrary
adaptive decryption after the challenge. -/
theorem independent_of_encrypt_eq
    (h : ∀ keys ∈ S.keygen.support,
      ∀ choice ∈ ((A.choose keys.1).run (S.decrypt keys.2)).support,
        S.encrypt keys.1 choice.1 = S.encrypt keys.1 choice.2.1) :
    InputIndependent (channel S A) := by
  refine (InputIndependent.stoch_iff _).mpr ⟨channel S A false, ?_⟩
  intro bit
  cases bit
  · rfl
  · unfold channel
    apply bind_congr_of_support
    intro keys hk
    apply bind_congr_of_support
    intro choice hc
    simp [h keys hk choice hc]

/-- Equal-message choices are a useful sanity check for any implementation of either stage. -/
theorem advantage_eq_zero_of_same_message
    (h : ∀ keys ∈ S.keygen.support,
      ∀ choice ∈ ((A.choose keys.1).run (S.decrypt keys.2)).support, choice.1 = choice.2.1) :
    advantage S A = 0 :=
  (advantage_eq_zero_iff S A).mpr (independent_of_encrypt_eq S A
    (fun keys hk choice hc => congrArg (S.encrypt keys.1) (h keys hk choice hc)))

end INDCCA2
