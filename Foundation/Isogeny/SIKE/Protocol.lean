module

public import Foundation.Isogeny.SIDH

/-!
# Historical SIKE algorithms 1 and 2

Correctness and implicit rejection only. The SIKE specification, chapter 0,
warns that the construction is insecure and must not be deployed.
-/

@[expose] public section

namespace SIKE

open SIDH
open scoped Classical
noncomputable section

/-- Uncompressed ciphertext, consisting of the ephemeral triple and masked message. -/
abbrev Cipher (F : Type) (n : Nat) := Triple F × BitVec n

/-- Sizes of the two torsion subgroups, message and derived key. -/
structure Sizes where
  /-- Exponent of the 2-power subgroup. -/
  two : Nat
  /-- Exponent of the 3-power subgroup. -/
  three : Nat
  /-- Width of the random message and rejection secret. -/
  n : Nat
  /-- Width of the final key. -/
  k : Nat

/-- The binary secret uses the entire interval. -/
abbrev Sizes.Left (w : Sizes) := BitVec w.two

/-- The ternary secret uses the specified power-of-two interval. -/
abbrev Sizes.Right (w : Sizes) := BitVec (Nat.log2 (3 ^ w.three))

variable {D : Geometry} {F : Type} [Field F] {w : Sizes}

/-- Arithmetic and the three hash interfaces from the specification. -/
structure Scheme (D : Geometry) (F : Type) [Field F] (w : Sizes) where
  /-- Common starting curve. -/
  start : D.Curve
  /-- Prime quotient operation. -/
  backend : D.Backend
  /-- Montgomery curve coordinates. -/
  model : Model D F
  /-- Two-adic torsion basis. -/
  left : Basis (D.Point start) (2 ^ w.two)
  /-- Three-adic torsion basis. -/
  right : Basis (D.Point start) (3 ^ w.three)
  /-- The binary subgroup avoids exceptional public points. -/
  high : 2 < 2 ^ w.two
  /-- The ternary subgroup avoids exceptional public points. -/
  large : 2 < 3 ^ w.three
  /-- Function F on a recovered j-invariant. -/
  mask : D.Value → BitVec w.n
  /-- Function G on the message and recipient key. -/
  coins : BitVec w.n → Triple F → w.Left
  /-- Function H on the candidate secret and full ciphertext. -/
  hash : BitVec w.n → Cipher F w.n → BitVec w.k

namespace Scheme

variable (S : Scheme D F w)

/-- First side of the SIDH exchange. -/
def alice : Side S.start := ⟨2, w.two, Nat.prime_two, S.high, S.left⟩

/-- Second side of the SIDH exchange. -/
def bob : Side S.start := ⟨3, w.three, Nat.prime_three, S.large, S.right⟩

/-- Ephemeral public key. -/
def first (r : w.Left) := S.alice.isogen S.bob S.backend S.model r.toNat

/-- Recipient public key. -/
def publicKey (s : w.Right) := S.bob.isogen S.alice S.backend S.model s.toNat

/-- Algorithm 1, encryption with explicit randomness. -/
def encrypt (pk : Triple F) (m : BitVec w.n) (r : w.Left) : Option (Cipher F w.n) :=
  (S.alice.isoex S.backend S.model r.toNat pk).map fun j => (S.first r, S.mask j ^^^ m)

/-- Algorithm 1, decryption. Invalid triples may return none. -/
def decrypt (s : w.Right) (c : Cipher F w.n) : Option (BitVec w.n) :=
  (S.bob.isoex S.backend S.model s.toNat c.1).map fun j => S.mask j ^^^ c.2

/-- Witness both successful parsing and recovery of the exact message. -/
theorem roundtrip (s : w.Right) (m : BitVec w.n) (r : w.Left) :
    ∃ c, S.encrypt (S.publicKey s) m r = some c ∧ c.1 = S.first r ∧ S.decrypt s c = some m := by
  have cop : Nat.Coprime (2 ^ w.two) (3 ^ w.three) := by
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨j, a, b⟩ := S.alice.agree S.bob S.backend S.model cop r.toNat s.toNat
  refine ⟨(S.first r, S.mask j ^^^ m), ?_, rfl, ?_⟩
  · rw [encrypt, publicKey, a]; rfl
  · simp [decrypt, first, b, ← BitVec.xor_assoc]

/-- Algorithm 2, key generation from the two independent private draws. -/
def keygen (fallback : BitVec w.n) (s : w.Right) :=
  (S.publicKey s, (fallback, s, S.publicKey s))

/-- Algorithm 2, encapsulation with an explicit message draw. -/
def encaps (pk : Triple F) (m : BitVec w.n) : Option (Cipher F w.n × BitVec w.k) :=
  (S.encrypt pk m (S.coins m pk)).map fun c => (c, S.hash m c)

/-- Re-encrypt the first component with coins derived from the recovered message. -/
def accept (s : w.Right) (pk : Triple F) (c : Cipher F w.n) : Option (BitVec w.n) :=
  (S.decrypt s c).bind fun m => if S.first (S.coins m pk) = c.1 then some m else none

/-- Algorithm 2, including fallback on parse failure or a mismatched first component. -/
def decaps (sk : BitVec w.n × w.Right × Triple F) (c : Cipher F w.n) :=
  S.hash ((S.accept sk.2.1 sk.2.2 c).getD sk.1) c

theorem correct (fallback m : BitVec w.n) (s : w.Right) :
    ∃ c k, S.encaps (S.keygen fallback s).1 m = some (c, k) ∧
      S.decaps (S.keygen fallback s).2 c = k := by
  obtain ⟨c, he, hf, hd⟩ := S.roundtrip s m (S.coins m (S.publicKey s))
  refine ⟨c, S.hash m c, ?_, ?_⟩
  · simp [encaps, keygen, he]
  · simp [decaps, keygen, accept, hd, hf]

/-- Checking c0 suffices for the full re-encryption test on a matching key pair. -/
theorem accept_iff (s : w.Right) (c : Cipher F w.n) (m : BitVec w.n) :
    S.accept s (S.publicKey s) c = some m ↔
      S.encrypt (S.publicKey s) m (S.coins m (S.publicKey s)) = some c := by
  obtain ⟨c', he, hf, hd⟩ := S.roundtrip s m (S.coins m (S.publicKey s))
  rw [he, Option.some.injEq]
  constructor
  · intro e
    obtain ⟨u, hu, ok⟩ := Option.bind_eq_some_iff.mp e
    split at ok
    next h =>
      cases Option.some.inj ok
      have fst := hf.trans h
      refine Prod.ext fst ?_
      rw [decrypt, fst] at hd
      rw [decrypt] at hu
      cases hj : S.bob.isoex S.backend S.model s.toNat c.1 <;> simp [hj] at hd hu
      have cancel (x y z : BitVec w.n) (eq : x ^^^ y = x ^^^ z) : y = z := by
        simpa [← BitVec.xor_assoc] using congrArg (x ^^^ ·) eq
      exact cancel _ _ _ (hd.trans hu.symm)
    · cases ok
  · rintro rfl
    simp [accept, hd, hf]

/-- Every ciphertext outside the deterministic encapsulation image uses H(s,c). -/
theorem fallback (seed : BitVec w.n) (s : w.Right) (c : Cipher F w.n)
    (bad : ∀ m, S.encrypt (S.publicKey s) m (S.coins m (S.publicKey s)) ≠ some c) :
    S.decaps (S.keygen seed s).2 c = S.hash seed c := by
  have h : S.accept s (S.publicKey s) c = none := by
    cases e : S.accept s (S.publicKey s) c with
    | none => rfl
    | some m => exact (bad m ((S.accept_iff _ _ _).mp e)).elim
  simp [decaps, keygen, h]

end Scheme
end
end SIKE
