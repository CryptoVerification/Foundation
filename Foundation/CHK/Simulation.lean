module

public import Foundation.CHK.Scheme
public import Foundation.Notions.PKE.INDCCA2.Goal

/-!
# Simulation using the selective-ID extraction oracle

The simulator commits to a freshly generated one-time verification key. It refuses the
entire target identity in both phases. Every other verified ciphertext can be decrypted
with one extraction request. The committed signing key is used once, on the IBE challenge.
-/

@[expose] public section

namespace CHK

open Foundation.Probability

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)

open scoped Classical in
/-- Answer every decryption request except those bearing the target verification key. -/
noncomputable def simulated (master : I.MasterKey) (target : S.PublicKey) (ct : Ciphertext S) :
    Option I.Message :=
  if ct.1 = target then none else decrypt S I master ct

open scoped Classical in
/-- Implement one simulated decryption with at most one non-target extraction. -/
noncomputable def handle (target : S.PublicKey) (ct : Ciphertext S) :
    I.Extraction (Option I.Message) :=
  if ct.1 = target then .done none
  else if S.verify ct.1 ct.2.1 ct.2.2 then
    .ask ct.1 fun key => .done (key.bind fun k => I.decrypt k ct.2.1)
  else .done none

theorem handle_bounded (target : S.PublicKey) (ct : Ciphertext S) :
    (handle S I target ct).Bounded 1 := by
  unfold handle
  split_ifs <;> simp [Query.Bounded]

/-- The handler needs only extraction access, even for malformed requests. -/
theorem run_handle (master : I.MasterKey) (target : S.PublicKey) (ct : Ciphertext S) :
    (handle S I target ct).run (I.extractExcept master target) =
      PMF.pure (simulated S I master target ct) := by
  by_cases h : ct.1 = target
  · simp [handle, simulated, h, Query.run]
  · cases hv : S.verify ct.1 ct.2.1 ct.2.2 <;>
      simp [handle, simulated, decrypt, h, hv, Query.run, I.extractExcept_of_ne master h]

/-- A decryption tree can be interpreted by the extraction oracle with exactly the simulated law. -/
theorem run_simulation {X : Type} (master : I.MasterKey) (target : S.PublicKey)
    (p : (scheme S I).Decryption X) :
    (p.handle (handle S I target)).run (I.extractExcept master target) =
      p.run (simulated S I master target) :=
  p.run_handle _ _ _ (run_handle S I master target)

variable (A : INDCCA2Adversary (scheme S I))

/-- Choose the target before IBE setup, retain the signing key, and sign only the challenge. -/
noncomputable def toIBE : I.Adversary where
  Init := S.PublicKey × S.SecretKey
  State := (S.PublicKey × S.SecretKey) × A.State
  commit := S.keygen.bind fun keys => PMF.pure (keys.1, keys)
  choose keys pk := do
    let choice ← (A.choose pk).handle (handle S I keys.1)
    pure (choice.1, choice.2.1, keys, choice.2.2)
  guess state ct :=
    .draw (S.sign state.1.2 ct) fun sig =>
      (A.guess state.2 (state.1.1, ct, sig)).handle (handle S I state.1.1)

/-- The extraction query budget is at most the original decryption budget in each stage. -/
theorem toIBE_bounded {before after : Nat} (h : A.Bounded before after) :
    (toIBE S I A).Bounded before after := by
  constructor
  · intro keys pk
    exact ((h.1 pk).handle (handle_bounded S I keys.1)).bind
      (m := 0) (fun _ => Query.bounded_pure _ 0)
  · intro state ct sig
    exact (h.2 state.2 (state.1.1, ct, sig)).handle (handle_bounded S I state.1.1)

end CHK
