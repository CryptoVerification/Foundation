module

public import Foundation.Crypto.Core.Family
public import Foundation.Notions.PKE.Basic
public import Foundation.Probability.Query

/-!
# Adaptive chosen-ciphertext security

The game interprets both stages of a query tree. Responses can be saved as private state.
The answer function is scoped to one stage, so all later requests go through the challenge
filter, even when the adversary prepared the requests before seeing the challenge.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

/-- Local sampling and adaptive decryption requests for a public-key scheme. -/
abbrev PKE.Decryption (S : PKE ProbComp) :=
  Query S.Ciphertext (Option S.Message)

/-- A two-stage adversary with adaptive requests and private state. -/
structure INDCCA2Adversary (S : PKE ProbComp) where
  /-- Information retained across the challenge. -/
  State : Type
  /-- Choose two challenge messages with access to unrestricted decryption. -/
  choose : S.PublicKey → S.Decryption (S.Message × S.Message × State)
  /-- Guess the bit with access to challenge-filtered decryption. -/
  guess : State → S.Ciphertext → S.Decryption Bool

/-- Separate worst-case request budgets for the two stages. -/
def INDCCA2Adversary.Bounded {S : PKE ProbComp} (A : INDCCA2Adversary S)
    (before after : Nat) : Prop :=
  (∀ pk, (A.choose pk).Bounded before) ∧ (∀ s ct, (A.guess s ct).Bounded after)

namespace INDCCA2

variable (S : PKE ProbComp)

open scoped Classical in
/-- After the challenge, reject exactly the challenge ciphertext at the oracle boundary. -/
noncomputable def afterChallenge (sk : S.SecretKey) (challenge ct : S.Ciphertext) :
    Option S.Message :=
  if ct = challenge then none else S.decrypt sk ct

/-- Replaying the challenge always yields rejection. -/
@[simp] theorem reject (sk : S.SecretKey) (challenge : S.Ciphertext) :
    afterChallenge S sk challenge challenge = none := by
  simp [afterChallenge]

/-- Other ciphertexts are answered by the original decryption algorithm. -/
theorem answer (sk : S.SecretKey) {challenge ct : S.Ciphertext} (h : ct ≠ challenge) :
    afterChallenge S sk challenge ct = S.decrypt sk ct := by
  simp [afterChallenge, h]

/-- The whole adaptive second stage depends only on answers away from the challenge. -/
theorem guess_congr (A : INDCCA2Adversary S) (s : A.State) (challenge : S.Ciphertext)
    (sk sk' : S.SecretKey)
    (h : ∀ ct, ct ≠ challenge → S.decrypt sk ct = S.decrypt sk' ct) :
    (A.guess s challenge).run (afterChallenge S sk challenge) =
      (A.guess s challenge).run (afterChallenge S sk' challenge) := by
  apply congrArg (A.guess s challenge).run
  funext ct
  by_cases he : ct = challenge
  · subst ct
    simp
  · rw [answer S sk he, answer S sk' he, h ct he]

/-- The left-or-right game returns whether the adversary guessed the fresh bit. -/
noncomputable def experiment (A : INDCCA2Adversary S) : ProbComp Bool :=
  S.keygen.bind fun keys =>
    ((A.choose keys.1).run (S.decrypt keys.2)).bind fun choice =>
      sampleBit.bind fun bit =>
        (S.encrypt keys.1 (if bit then choice.2.1 else choice.1)).bind fun ct =>
          ((A.guess choice.2.2 ct).run (afterChallenge S keys.2 ct)).bind fun guess =>
            PMF.pure (guess == bit)

/-- Probability of a correct guess. -/
noncomputable def successProb (A : INDCCA2Adversary S) : ℝ≥0∞ :=
  eventProb (experiment S A) (· = true)

/-- Absolute distance from success probability one half, in the IND-CPA convention. -/
noncomputable def advantage (A : INDCCA2Adversary S) : ℝ≥0∞ :=
  guessingAdvantage (successProb S A)

end INDCCA2

/-- Concrete IND-CCA2 as a quantitative security goal. -/
noncomputable def INDCCA2 : CryptoGoal where
  Instance := fun _ => PKE ProbComp
  Adversary := fun _ S => INDCCA2Adversary S
  advantage := fun _ S A => INDCCA2.advantage S A

/-- Restrict decryption requests separately before and after the challenge at each parameter. -/
noncomputable def INDCCA2.queryClass (before after : Nat → Nat) : AdversaryClass INDCCA2 where
  admissible _ A := ∀ n, INDCCA2Adversary.Bounded (A n) (before n) (after n)
