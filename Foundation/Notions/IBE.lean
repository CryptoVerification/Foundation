module

public import Foundation.Crypto.Core.Family
public import Foundation.Probability.Query

/-!
# Selective-identity security of identity-based encryption

The target identity is committed before setup. Both phases may adaptively extract keys for
other identities. This interface uses deterministic extraction, so a master key also defines
a deterministic decryption algorithm for the resulting public-key scheme.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

/-- Identity-based encryption with explicit identity and ciphertext spaces. -/
structure IBE (Id Ciphertext : Type) where
  /-- Public parameters. -/
  PublicKey : Type
  /-- Master secret used for extraction. -/
  MasterKey : Type
  /-- Private decryption keys for individual identities. -/
  PrivateKey : Type
  /-- Plaintexts. -/
  Message : Type
  /-- Sample public parameters and the master secret. -/
  setup : PMF (PublicKey × MasterKey)
  /-- Derive a private key for the given identity. -/
  extract : MasterKey → Id → PrivateKey
  /-- Encrypt to an identity. -/
  encrypt : PublicKey → Id → Message → PMF Ciphertext
  /-- Decrypt with an extracted key. -/
  decrypt : PrivateKey → Ciphertext → Option Message

namespace IBE

variable {Id C : Type} (I : IBE Id C)

/-- Correctness for every identity, supported setup and honest ciphertext. -/
def Correct : Prop :=
  ∀ pk master id m ct, (pk, master) ∈ I.setup.support →
    ct ∈ (I.encrypt pk id m).support → I.decrypt (I.extract master id) ct = some m

/-- Identity key requests, answered with rejection for the reserved identity. -/
abbrev Extraction := Query Id (Option I.PrivateKey)

/-- The selective-ID CPA adversary, including the initial commitment stage. -/
structure Adversary where
  /-- Private information produced along with the target identity. -/
  Init : Type
  /-- Private information retained across the challenge. -/
  State : Type
  /-- Commit to a target identity before seeing the public parameters. -/
  commit : PMF (Id × Init)
  /-- Select challenge messages after learning the public parameters. -/
  choose : Init → I.PublicKey → I.Extraction (I.Message × I.Message × State)
  /-- Guess the challenge bit after seeing the ciphertext. -/
  guess : State → C → I.Extraction Bool

/-- Worst-case bounds on the number of extraction requests in each phase. -/
def Adversary.Bounded {I : IBE Id C} (A : I.Adversary) (before after : Nat) : Prop :=
  (∀ init pk, (A.choose init pk).Bounded before) ∧ (∀ s ct, (A.guess s ct).Bounded after)

open scoped Classical in
/-- The target's private key is unavailable throughout the experiment. -/
noncomputable def extractExcept (master : I.MasterKey) (target id : Id) : Option I.PrivateKey :=
  if id = target then none else some (I.extract master id)

@[simp] theorem extractExcept_self (master : I.MasterKey) (target : Id) :
    I.extractExcept master target target = none := by
  simp [extractExcept]

theorem extractExcept_of_ne (master : I.MasterKey) {target id : Id} (h : id ≠ target) :
    I.extractExcept master target id = some (I.extract master id) := by
  simp [extractExcept, h]

/-- Single-challenge selective-ID CPA experiment. -/
noncomputable def experiment (A : I.Adversary) : PMF Bool :=
  A.commit.bind fun init =>
    I.setup.bind fun keys =>
      let answer := I.extractExcept keys.2 init.1
      ((A.choose init.2 keys.1).run answer).bind fun choice =>
        sampleBit.bind fun bit =>
          (I.encrypt keys.1 init.1 (if bit then choice.2.1 else choice.1)).bind fun ct =>
            ((A.guess choice.2.2 ct).run answer).bind fun guess =>
              PMF.pure (guess == bit)

/-- Absolute deviation from guessing at random. -/
noncomputable def advantage (A : I.Adversary) : ℝ≥0∞ :=
  guessingAdvantage (eventProb (I.experiment A) (· = true))

/-- Selective-ID CPA for a family of identity and ciphertext spaces. -/
noncomputable def selective (ids ciphertexts : Nat → Type) : CryptoGoal where
  Instance n := IBE (ids n) (ciphertexts n)
  Adversary _ scheme := scheme.Adversary
  advantage _ scheme A := scheme.advantage A

/-- Restrict extraction requests separately before and after the challenge at each parameter. -/
noncomputable def queryClass {ids ciphertexts : Nat → Type} (before after : Nat → Nat) :
    AdversaryClass (selective ids ciphertexts) where
  admissible _ A := ∀ n, Adversary.Bounded (A n) (before n) (after n)

end IBE
