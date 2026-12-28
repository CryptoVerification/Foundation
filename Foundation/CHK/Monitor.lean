module

public import Foundation.CHK.Simulation
public import Foundation.Probability.Query.Monitor

/-!
# Witnesses for differences between the CHK decryption policies

Before the challenge every valid signed ciphertext under the target key is a witness.
After the challenge the exact signed pair is excluded, since both policies reject its replay.
-/

@[expose] public section

namespace CHK

open Foundation.Probability

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)

open scoped Classical in
/-- Report a valid fresh pair under the reserved verification key. -/
noncomputable def flag (target : S.PublicKey) (previous : Option (OneTime.Pair S))
    (ct : Ciphertext S) : Option (OneTime.Pair S) :=
  if ct.1 = target ∧ OneTime.accepts S target previous ct.2 then some ct.2 else none

/-- Every reported witness wins the strong one-time game. -/
theorem flag_accepts {target : S.PublicKey} {previous : Option (OneTime.Pair S)}
    {ct : Ciphertext S} {w : OneTime.Pair S} (h : flag S target previous ct = some w) :
    OneTime.accepts S target previous w = true := by
  unfold flag at h
  split at h
  · rename_i hf
    exact (Option.some.inj h) ▸ hf.2
  · contradiction

/-- The challenge itself never raises an alarm after signing. -/
@[simp] theorem flag_replay (target : S.PublicKey) (pair : OneTime.Pair S) :
    flag S target (some pair) (target, pair) = none := by
  simp [flag]

private theorem decrypt_eq_simulated (master : I.MasterKey) (target : S.PublicKey)
    (previous : Option (OneTime.Pair S)) (ct : Ciphertext S)
    (h : flag S target previous ct = none)
    (fresh : ct.1 = target → some ct.2 ≠ previous) :
    decrypt S I master ct = simulated S I master target ct := by
  by_cases hk : ct.1 = target
  · have hv : S.verify target ct.2.1 ct.2.2 ≠ true := by
      intro valid
      have accept := (OneTime.accepts_iff S target previous ct.2).mpr ⟨valid, fresh hk⟩
      simp only [flag, hk, accept, and_self, ↓reduceIte, reduceCtorEq] at h
    simp [decrypt, simulated, hk, hv]
  · simp [simulated, hk]

/-- Prior to signing, the policies agree on every unflagged request. -/
theorem before_agree (master : I.MasterKey) (target : S.PublicKey) (ct : Ciphertext S)
    (h : flag S target none ct = none) :
    decrypt S I master ct = simulated S I master target ct :=
  decrypt_eq_simulated S I master target none ct h (fun _ => by simp)

/-- After signing, replay is rejected by both policies. A different valid signature on the
same inner ciphertext remains a witness, as required by strong unforgeability. -/
theorem after_agree (master : I.MasterKey) (target : S.PublicKey) (pair : OneTime.Pair S)
    (ct : Ciphertext S) (h : flag S target (some pair) ct = none) :
    INDCCA2.afterChallenge (scheme S I) master (target, pair) ct =
      simulated S I master target ct := by
  by_cases replay : ct = (target, pair)
  · subst ct
    rw [INDCCA2.reject]
    simp [simulated]
  · rw [INDCCA2.answer (scheme S I) master replay]
    exact decrypt_eq_simulated S I master target (some pair) ct h
      (fun hk he => replay (Prod.ext hk (Option.some.inj he)))

end CHK
