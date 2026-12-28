module

public import Foundation.Crypto.Core.Goal
public import Foundation.Notions.Signature.Basic
public import Foundation.Probability.Discrete

/-!
# Strong one-time unforgeability

The program may output a candidate immediately or ask for one signature before outputting a
candidate. Freshness concerns the whole message-signature pair. A different valid signature on
the signed message therefore counts as a successful forgery.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

/-- Every signature produced under a supported key pair verifies. -/
def SignatureScheme.Correct (S : SignatureScheme ProbComp) : Prop :=
  ∀ vk sk m sig, (vk, sk) ∈ S.keygen.support → sig ∈ (S.sign sk m).support →
    S.verify vk m sig = true

namespace OneTime

variable (S : SignatureScheme ProbComp)

/-- A candidate message and signature. -/
abbrev Pair := S.Message × S.Signature

/-- A strategy with at most one signing query. The continuation may give up. -/
inductive Attempt where
  /-- Submit a pair without requesting a signature. -/
  | submit (pair : Pair S)
  /-- Obtain one signature and then submit a candidate or give up. -/
  | sign (message : S.Message) (next : S.Signature → PMF (Option (Pair S)))

/-- A strategy chosen using the verification key and private randomness. -/
structure Adversary : Type 1 where
  /-- Issue an immediate submission or a single signing request. -/
  play : S.PublicKey → PMF (Attempt S)

open scoped Classical in
/-- Strong freshness excludes exactly the pair returned by the signing oracle. -/
noncomputable def accepts (vk : S.PublicKey) (previous : Option (Pair S))
    (pair : Pair S) : Bool :=
  S.verify vk pair.1 pair.2 && decide (some pair ≠ previous)

@[simp] theorem accepts_iff (vk : S.PublicKey) (previous : Option (Pair S)) (pair : Pair S) :
    accepts S vk previous pair = true ↔
      S.verify vk pair.1 pair.2 = true ∧ some pair ≠ previous := by
  simp [accepts]

@[simp] theorem reject_replay (vk : S.PublicKey) (pair : Pair S) :
    accepts S vk (some pair) pair = false := by
  simp [accepts]

/-- Check the outcome after a signing query. Giving up always loses. -/
noncomputable def finish (vk : S.PublicKey) (previous : Pair S) :
    Option (Pair S) → PMF Bool
  | none => PMF.pure false
  | some pair => PMF.pure (accepts S vk (some previous) pair)

/-- The signing key is available only to the game. -/
noncomputable def evaluate (vk : S.PublicKey) (sk : S.SecretKey) : Attempt S → PMF Bool
  | .submit pair => PMF.pure (accepts S vk none pair)
  | .sign m next =>
    (S.sign sk m).bind fun sig => (next sig).bind (finish S vk (m, sig))

/-- Strong one-time signature game. -/
noncomputable def experiment (A : Adversary S) : PMF Bool :=
  S.keygen.bind fun keys => (A.play keys.1).bind (evaluate S keys.1 keys.2)

/-- Probability of a valid fresh pair, including success before the first signing query. -/
noncomputable def successProb (A : Adversary S) : ℝ≥0∞ :=
  eventProb (experiment S A) (· = true)

/-- Strong one-time unforgeability as a quantitative security goal. -/
noncomputable def strong : CryptoGoal where
  Instance _ := SignatureScheme ProbComp
  Adversary _ scheme := Adversary scheme
  advantage _ scheme A := successProb scheme A

end OneTime
