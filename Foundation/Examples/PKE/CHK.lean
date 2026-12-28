module

public import Foundation.CHK

/-!
# Using the CHK security theorems

An ordinary proof needs only the two translated bounds. A replay-only strategy also checks the
whole one-time experiment, independently of the two underlying algorithms.
-/

@[expose] public section

namespace CHKExamples

open Foundation.Probability
open scoped ENNReal

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)

example (hs : S.Correct) (hi : I.Correct) : (CHK.scheme S I).Correct :=
  CHK.correct S I hs hi

example (A : INDCCA2Adversary (CHK.scheme S I)) (ε δ : ℝ≥0∞)
    (hi : I.advantage (CHK.toIBE S I A) ≤ ε)
    (hs : OneTime.successProb S (CHK.toOneTime S I A) ≤ δ) :
    INDCCA2.advantage (CHK.scheme S I) A ≤ ε + δ :=
  (CHK.advantage_le S I A).trans (add_le_add hi hs)

example (A : INDCCA2Adversary (CHK.scheme S I)) (q r : Nat) (h : A.Bounded q r) :
    (CHK.toIBE S I A).Bounded q r :=
  CHK.toIBE_bounded S I A h

/-- A valid new signature on the same inner ciphertext is a fresh pair. -/
example (vk : S.PublicKey) (ct : S.Message) (old fresh : S.Signature)
    (valid : S.verify vk ct fresh = true) (different : fresh ≠ old) :
    CHK.flag S vk (some (ct, old)) (vk, ct, fresh) = some (ct, fresh) := by
  simp [CHK.flag, valid, different]

/-- Before signing there is no excluded pair. -/
example (vk : S.PublicKey) (ct : S.Message) (sig : S.Signature)
    (valid : S.verify vk ct sig = true) :
    CHK.flag S vk none (vk, ct, sig) = some (ct, sig) := by
  simp [CHK.flag, valid]

/-- An invalid signature is never reported. -/
example (vk : S.PublicKey) (ct : S.Message) (sig : S.Signature)
    (invalid : S.verify vk ct sig = false) (prior : Option (OneTime.Pair S)) :
    CHK.flag S vk prior (vk, ct, sig) = none := by
  simp [CHK.flag, invalid]

/-- Try a single replay after selecting two identical messages. -/
noncomputable def replay (m : I.Message) : INDCCA2Adversary (CHK.scheme S I) where
  State := Unit
  choose _ := .done (m, m, ())
  guess _ ct := .ask ct fun reply => .done reply.isNone

example (m : I.Message) : (replay S I m).Bounded 0 1 := by
  simp [replay, INDCCA2Adversary.Bounded, Query.Bounded]

/-- An exact replay cannot contribute to the signature error, even if the signature verifies. -/
theorem replay_no_witness (m : I.Message) :
    OneTime.experiment S (CHK.toOneTime S I (replay S I m)) = PMF.pure false := by
  rw [CHK.experiment_monitored]
  unfold CHK.monitored
  simp [replay, Query.monitor, CHK.firstCost, CHK.attempt, OneTime.evaluate,
    CHK.secondPhase, CHK.candidate, OneTime.finish]

/-- The real processing of the replay also leaves the guess independent of the bit. -/
example (m : I.Message) : InputIndependent (INDCCA2.channel (CHK.scheme S I) (replay S I m)) := by
  rw [← INDCCA2.advantage_eq_zero_iff]
  apply INDCCA2.advantage_eq_zero_of_same_message
  intro keys _ choice h
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
  rfl

/-- Add separate decryption caps without having to prove a new time-class translation. -/
example (signatures : Nat → SignatureScheme ProbComp)
    (encryption : ∀ n, IBE (signatures n).PublicKey (signatures n).Message)
    {C : AdversaryClass INDCCA2} {D : AdversaryClass (CHK.selective signatures)}
    {E : AdversaryClass OneTime.strong} (before after : Nat → Nat)
    (maps : CHK.Preserves signatures encryption C D E)
    (hi : SecureOnWithin (CHK.selective signatures)
      (D.inter (IBE.queryClass before after)) encryption)
    (hs : SecureOnWithin OneTime.strong E signatures) :
    SecureOnWithin INDCCA2 (C.inter (INDCCA2.queryClass before after))
      (CHK.family signatures encryption) :=
  CHK.secure signatures encryption (maps.withQueries before after) hi hs

end CHKExamples
