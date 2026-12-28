module

public import Foundation.CHK.Simulation

/-!
# Real and simulated CHK games

Both games use the same order of sampling. The fresh signing keys can be sampled before
IBE setup because the real adversary has no access to them during its first phase.
-/

@[expose] public section

namespace CHK

open Foundation.Probability

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)
    (A : INDCCA2Adversary (scheme S I))

/-- One challenge with fixed keys and separate decryption policies for each phase. -/
noncomputable def trial (keys : S.PublicKey × S.SecretKey) (pk : I.PublicKey)
    (before : Ciphertext S → Option I.Message)
    (after : Ciphertext S → Ciphertext S → Option I.Message) : PMF Bool :=
  ((A.choose pk).run before).bind fun choice =>
    sampleBit.bind fun bit =>
      (I.encrypt pk keys.1 (if bit then choice.2.1 else choice.1)).bind fun ct =>
        (S.sign keys.2 ct).bind fun sig =>
          let challenge := (keys.1, ct, sig)
          ((A.guess choice.2.2 challenge).run (after challenge)).bind fun guess =>
            PMF.pure (guess == bit)

/-- The ordinary game refuses only the exact challenge and only after issuing it. -/
noncomputable def real (keys : S.PublicKey × S.SecretKey)
    (setup : I.PublicKey × I.MasterKey) : PMF Bool :=
  trial S I A keys setup.1 (decrypt S I setup.2)
    (INDCCA2.afterChallenge (scheme S I) setup.2)

/-- The simulated game refuses all ciphertexts for the reserved identity in both phases. -/
noncomputable def ideal (keys : S.PublicKey × S.SecretKey)
    (setup : I.PublicKey × I.MasterKey) : PMF Bool :=
  let answer := simulated S I setup.2 keys.1
  trial S I A keys setup.1 answer (fun _ => answer)

/-- Move the fresh signing-key draw outward over the bit, message choice, and IBE setup. -/
theorem experiment_real :
    INDCCA2.experiment (scheme S I) A =
      S.keygen.bind fun keys => I.setup.bind (real S I A keys) := by
  unfold INDCCA2.experiment
  rw [PMF.bind_comm S.keygen I.setup]
  apply congrArg (PMF.bind I.setup)
  funext k
  unfold real trial
  rw [PMF.bind_comm S.keygen ((A.choose k.1).run (decrypt S I k.2))]
  apply congrArg (PMF.bind ((A.choose k.1).run (decrypt S I k.2)))
  funext choice
  rw [PMF.bind_comm S.keygen sampleBit]
  simp only [encrypt, PMF.bind_bind, PMF.pure_bind]

/-- The simulated game is exactly the selective-ID game for the translated adversary. -/
theorem experiment_ideal :
    I.experiment (toIBE S I A) =
      S.keygen.bind fun keys => I.setup.bind (ideal S I A keys) := by
  simp only [IBE.experiment, toIBE, PMF.bind_bind, PMF.pure_bind, Query.run_bind,
    Query.run_pure, Query.run, run_simulation S I]
  rfl

end CHK
