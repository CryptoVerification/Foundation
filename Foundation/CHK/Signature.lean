module

public import Foundation.CHK.Monitor

/-!
# The strong one-time signature reduction

Run IBE setup locally. A pre-challenge witness needs no signing query. Otherwise request one
signature on the inner challenge and return the first valid fresh pair found after signing.
The reduction gets the verification key only and never needs the one-time secret key.
-/

@[expose] public section

namespace CHK

open Foundation.Probability

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)
    (A : INDCCA2Adversary (scheme S I))

/-- The result of the first monitored phase is a witness or the choice of messages and state. -/
abbrev First := OneTime.Pair S ⊕ (I.Message × I.Message × A.State)

/-- Discard the final guess. Only a detected witness is a candidate. -/
def candidate : OneTime.Pair S ⊕ Bool → Option (OneTime.Pair S)
  | .inl pair => some pair
  | .inr _ => none

/-- Inspect the second phase using the single signature received from the challenger. -/
noncomputable def secondPhase (vk : S.PublicKey) (master : I.MasterKey)
    (state : A.State) (ct : S.Message) (sig : S.Signature) : PMF (Option (OneTime.Pair S)) :=
  ((A.guess state (vk, ct, sig)).monitor (simulated S I master vk)
    (flag S vk (some (ct, sig)))).bind fun outcome => PMF.pure (candidate S outcome)

/-- A witness before signing is sufficient. Otherwise ask for one signature. -/
noncomputable def attempt (vk : S.PublicKey) (setup : I.PublicKey × I.MasterKey) :
    First S I A → PMF (OneTime.Attempt S)
  | .inl w => PMF.pure (.submit w)
  | .inr choice =>
    sampleBit.bind fun bit =>
      (I.encrypt setup.1 vk (if bit then choice.2.1 else choice.1)).bind fun ct =>
        PMF.pure (.sign ct (secondPhase S I A vk setup.2 choice.2.2 ct))

/-- Strong one-time adversary obtained from the CCA2 adversary. -/
noncomputable def toOneTime : OneTime.Adversary S where
  play vk :=
    I.setup.bind fun setup =>
      ((A.choose setup.1).monitor (simulated S I setup.2 vk) (flag S vk none)).bind
        (attempt S I A vk setup)

/-- Scoring the result of the second monitored phase. -/
noncomputable def secondCost (vk : S.PublicKey) (pair : OneTime.Pair S)
    (outcome : OneTime.Pair S ⊕ Bool) : PMF Bool :=
  OneTime.finish S vk pair (candidate S outcome)

/-- Scoring the result of the first monitored phase, including the possible signing query. -/
noncomputable def firstCost (keys : S.PublicKey × S.SecretKey)
    (setup : I.PublicKey × I.MasterKey) (outcome : First S I A) : PMF Bool :=
  (attempt S I A keys.1 setup outcome).bind (OneTime.evaluate S keys.1 keys.2)

/-- A clear first phase leaves the monitored challenge and second phase. -/
theorem firstCost_continue (keys : S.PublicKey × S.SecretKey) (setup : I.PublicKey × I.MasterKey)
    (choice : I.Message × I.Message × A.State) :
    firstCost S I A keys setup (.inr choice) =
      sampleBit.bind fun bit =>
        (I.encrypt setup.1 keys.1 (if bit then choice.2.1 else choice.1)).bind fun ct =>
          (S.sign keys.2 ct).bind fun sig =>
            ((A.guess choice.2.2 (keys.1, ct, sig)).monitor (simulated S I setup.2 keys.1)
              (flag S keys.1 (some (ct, sig)))).bind (secondCost S keys.1 (ct, sig)) := by
  simp only [firstCost, attempt, PMF.bind_bind, PMF.pure_bind, OneTime.evaluate, secondPhase]
  rfl

/-- Conditional one-time game for fixed signing keys and IBE setup. -/
noncomputable def monitored (keys : S.PublicKey × S.SecretKey)
    (setup : I.PublicKey × I.MasterKey) : PMF Bool :=
  ((A.choose setup.1).monitor (simulated S I setup.2 keys.1) (flag S keys.1 none)).bind
    (firstCost S I A keys setup)

/-- The monitored law is exactly that of the one-time experiment for the constructed strategy. -/
theorem experiment_monitored :
    OneTime.experiment S (toOneTime S I A) =
      S.keygen.bind fun keys => I.setup.bind (monitored S I A keys) := by
  simp only [OneTime.experiment, toOneTime, PMF.bind_bind]
  rfl

end CHK
