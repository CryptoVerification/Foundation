module

public import Foundation.Machine.FiniteRandomness
public import Foundation.Symmetric.EncryptThenMAC.OneBitEncryption
public import Foundation.Symmetric.EncryptThenMAC.OneUsePrivacy
public import Foundation.Symmetric.EncryptThenMAC.Security

/-!
# Perfect privacy for one-use bit encryption

Perfect privacy of the actual one-use encryption semantics, for arbitrary
finite adaptive attacks, including arbitrarily many exhausted-key requests.
-/

@[expose] public section

namespace Foundation.Symmetric.EncryptThenMAC.OneBitEncryption
open Foundation.Probability CryptoOracle
open scoped ENNReal

def xorEquiv (message : Bool) : Bool ≃ Bool where
  toFun := fun key => Bool.xor key message
  invFun := fun ciphertext => Bool.xor ciphertext message
  left_inv := by intro key; cases key <;> cases message <;> rfl
  right_inv := by intro ciphertext; cases ciphertext <;> cases message <;> rfl

theorem xor_uniform (message : Bool) :
    sampleBit.map (fun key => Bool.xor key message) = sampleBit :=
  Machine.uniform_map_equiv (xorEquiv message)

noncomputable def privacyContract : OneUsePrivacy scheme where
  toOneUseEncryption := oneUseContract
  distribution := fun _ => sampleBit
  law := fun _ message => xor_uniform message

theorem oracle_unused (n : Nat) (key side : Bool) (request : Bool × Bool) :
    encryptionOracle scheme n key side false request =
      PMF.pure (true, some (Bool.xor key (selected side request))) := rfl

theorem oracle_used (n : Nat) (key side : Bool) (request : Bool × Bool) :
    encryptionOracle scheme n key side true request = PMF.pure (true, none) := rfl

/-- The exhaustion state remains exhausted and reveals no further key data. -/
theorem exhausted_result (n : Nat) (leftKey rightKey leftSide rightSide : Bool)
    (attack : EncryptionAttack scheme n) :
    (attack.run (encryptionOracle scheme n leftKey leftSide) true).map Outcome.result =
      (attack.run (encryptionOracle scheme n rightKey rightSide) true).map Outcome.result :=
  (privacyContract.exhausted_result n leftKey leftSide attack).trans
    (privacyContract.exhausted_result n rightKey rightSide attack).symm

noncomputable def programGame (n : Nat) (side : Bool)
    (attack : EncryptionAttack scheme n) : PMF Bool :=
  sampleBit.bind fun key =>
    (attack.run (encryptionOracle scheme n key side) false).map Outcome.result

/-- The first ciphertext is uniform; all later responses are failures. -/
theorem query_game (n : Nat) (side : Bool) (request : Bool × Bool)
    (next : Option Bool → EncryptionAttack scheme n) :
    programGame n side (.query request next) =
      sampleBit.bind (fun ciphertext =>
        ((next (some ciphertext)).run (encryptionOracle scheme n false false) true).map
          Outcome.result) := by
  refine (privacyContract.query_game n side request next).trans ?_
  refine congrArg (PMF.bind sampleBit) (funext fun ciphertext => ?_)
  exact (privacyContract.exhausted_result n false false (next (some ciphertext))).symm

/-- No query bound is needed beyond finiteness of the attack program. -/
theorem program_perfect (n : Nat) (attack : EncryptionAttack scheme n) :
    programGame n false attack = programGame n true attack := by
  exact privacyContract.program_perfect n attack

/-- Independent randomized selection of an attack also preserves exact secrecy. -/
theorem game_perfect (n : Nat) (attacks : PMF (EncryptionAttack scheme n)) :
    encryptionGame scheme n false attacks = encryptionGame scheme n true attacks := by
  exact privacyContract.game_perfect n attacks

theorem advantage_zero (n : Nat) (attacks : PMF (EncryptionAttack scheme n)) :
    (encryptionGoal scheme).advantage n () attacks = 0 := by
  exact privacyContract.advantage_zero n attacks

/-- Authenticating the ciphertext with an independently sampled MAC key
preserves perfect privacy via the existing semantic reduction. -/
theorem privacy_perfect (M : MAC scheme.Ciphertext) (n : Nat) (attack : PrivacyAttack scheme M n) :
    privacyGame scheme M n false attack = privacyGame scheme M n true attack := by
  exact privacyContract.privacy_perfect M n attack

end Foundation.Symmetric.EncryptThenMAC.OneBitEncryption
