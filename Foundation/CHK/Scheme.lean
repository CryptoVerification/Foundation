module

public import Foundation.Notions.IBE
public import Foundation.Notions.PKE.Correctness
public import Foundation.Notions.Signature.OneTime

/-!
# The Canetti–Halevi–Katz transformation

A fresh one-time verification key is the recipient identity for each IBE encryption.
The signature authenticates the inner ciphertext. The public-key scheme's secret key
is the IBE master secret.
-/

@[expose] public section

namespace CHK

open Foundation.Probability

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)

/-- A verification key together with a signed IBE ciphertext. -/
abbrev Ciphertext := S.PublicKey × OneTime.Pair S

/-- Encrypt to a fresh verification key and sign the resulting ciphertext once. -/
noncomputable def encrypt (pk : I.PublicKey) (m : I.Message) : PMF (Ciphertext S) :=
  S.keygen.bind fun keys =>
    (I.encrypt pk keys.1 m).bind fun ct =>
      (S.sign keys.2 ct).bind fun sig => PMF.pure (keys.1, ct, sig)

/-- Check the signature before extracting the identity's decryption key. -/
def decrypt (master : I.MasterKey) (ct : Ciphertext S) : Option I.Message :=
  if S.verify ct.1 ct.2.1 ct.2.2 then I.decrypt (I.extract master ct.1) ct.2.1 else none

/-- Public-key encryption from IBE and a one-time signature scheme. -/
noncomputable abbrev scheme : PKE ProbComp where
  PublicKey := I.PublicKey
  SecretKey := I.MasterKey
  Message := I.Message
  Ciphertext := Ciphertext S
  keygen := I.setup
  encrypt := encrypt S I
  decrypt := decrypt S I

/-- Supported honest ciphertexts decrypt correctly under the two correctness hypotheses. -/
theorem correct (hS : S.Correct) (hI : I.Correct) : (scheme S I).Correct := by
  intro m pk master ct hkeys hct
  obtain ⟨⟨vk, sk⟩, hs, hct⟩ := (PMF.mem_support_bind_iff _ _ _).mp hct
  obtain ⟨c, hc, hct⟩ := (PMF.mem_support_bind_iff _ _ _).mp hct
  obtain ⟨sig, hsig, hct⟩ := (PMF.mem_support_bind_iff _ _ _).mp hct
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hct
  change decrypt S I master (vk, c, sig) = some m
  simp only [decrypt, hS vk sk c sig hs hsig, ↓reduceIte]
  exact hI pk master vk m c hkeys hc

end CHK
