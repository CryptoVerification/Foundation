module

public import Foundation.Isogeny.SQIsign.Wire.Signature
public import Foundation.SQIsign.Game

/-!
# Connecting wire signatures to an SQIsign arithmetic suite

A suite supplies the interpretation of valid curve coefficients and hints.
It may reject additional values. Successful interpretations must preserve
the exact coefficient and both components of each hint.
-/

@[expose] public section

namespace SQIsign.Wire

open Foundation.Probability

/-- A partial interpretation that preserves canonical representations. -/
structure Representation (X Y : Type) where
  /-- Encode a semantic value as fields. -/
  put : X → Y
  /-- Check a field and interpret it if possible. -/
  get : Y → Option X
  /-- Every represented value decodes. -/
  get_put : ∀ x, get (put x) = some x
  /-- Successful interpretation preserves all bits of the field. -/
  put_get : ∀ y x, get y = some x → put x = y

/-- Direct representation for suites already using the Chapter 6 fields. -/
def Representation.identity (X : Type) : Representation X X :=
  ⟨id, some, fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩

/-- Only the two abstract fields of `Suite` need interpretation. -/
structure Interface (S : Suite) where
  /-- Public and auxiliary Montgomery coefficients. -/
  curve : Representation S.Curve (Coefficient S.params)
  /-- One-byte basis hint. -/
  basis : Representation S.BasisHint Hint

namespace Interface

variable {S : Suite} (I : Interface S)

/-- Transmit a Chapter 6 public key. -/
def key (x : S.Key) : Bytes :=
  (publicKey S.params).write (I.curve.put x.1, I.basis.put x.2)

theorem key_size (x : S.Key) : (I.key x).length = publicKeyBytes S.params :=
  key_length _ _

/-- Parse the two coordinates and basis hint, then interpret them. -/
def readKey (b : Bytes) : Option S.Key := do
  let (a, h) ← (publicKey S.params).decode b
  let u ← I.curve.get a
  let v ← I.basis.get h
  return (u, v)

theorem readKey_iff (b : Bytes) (x : S.Key) : I.readKey b = some x ↔ I.key x = b := by
  constructor
  · intro h
    obtain ⟨⟨a, c⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, h₃, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simpa only [key, I.curve.put_get _ _ h₂, I.basis.put_get _ _ h₃] using
      ((publicKey S.params).decode_iff _ _).mp h₁
  · rintro rfl
    simp [readKey, key, I.curve.get_put, I.basis.get_put]

/-- Move from the suite's types to the concrete signed payload. -/
def fields (σ : S.Signature) : Signature S.params :=
  (σ.1, ⟨I.curve.put σ.2.aux, σ.2.matrix, I.basis.put σ.2.auxHint,
    I.basis.put σ.2.challengeHint⟩)

/-- Interpret checked fields in the suite's arithmetic types. -/
def interpret (σ : Signature S.params) : Option S.Signature := do
  let a ← I.curve.get σ.2.aux
  let u ← I.basis.get σ.2.auxHint
  let v ← I.basis.get σ.2.challengeHint
  return (σ.1, ⟨a, σ.2.matrix, u, v⟩)

theorem interpret_fields (σ : S.Signature) : I.interpret (I.fields σ) = some σ := by
  simp [interpret, fields, I.curve.get_put, I.basis.get_put]

theorem fields_interpret (σ : Signature S.params) (τ : S.Signature)
    (h : I.interpret σ = some τ) : I.fields τ = σ := by
  unfold interpret at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  simp [fields, I.curve.put_get _ _ ha, I.basis.put_get _ _ hu, I.basis.put_get _ _ hv]

/-- Encode an already packed signature. -/
def encode (σ : S.Signature) := Wire.encode S.params (I.fields σ)

/-- Structural validation followed by semantic interpretation. -/
def decode (b : Bytes) := (Wire.decode S.params b).bind I.interpret

theorem decode_iff (b : Bytes) (σ : S.Signature) :
    I.decode b = some σ ↔ I.encode σ = b ∧ normalize σ.2.matrix = σ.2.matrix := by
  constructor
  · intro h
    obtain ⟨τ, ht, hs⟩ := Option.bind_eq_some_iff.mp h
    rw [← I.fields_interpret τ σ hs] at ht
    exact (Wire.decode_iff _ _ _).mp ht
  · rintro ⟨rfl, hc⟩
    rw [decode, encode, Wire.roundtrip S.params (I.fields σ) hc]
    exact I.interpret_fields σ

/-- Every actual `Suite.pack` output survives byte serialization. -/
theorem pack (c : S.Challenge) (r : S.Body) :
    I.decode (I.encode (S.pack c r)) = some (S.pack c r) :=
  (I.decode_iff _ _).mpr ⟨rfl, normalize_idem _⟩

/-- Curve recovery is unchanged after parsing a packed signature. -/
theorem recover (x : S.Key) (c : S.Challenge) (r : S.Body) :
    (I.decode (I.encode (S.pack c r))).bind (S.recover x) =
      S.kani (S.quotient x c) (S.pack c r).2 := by
  rw [I.pack, Option.bind_some, S.recover_pack]

noncomputable section

/-- Invalid encodings are rejected before querying the verification hash. -/
def verify {M : Type} (x : S.Key) (m : M) (b : Bytes) :
    Query (S.Curve × M) S.Challenge Bool :=
  match I.decode b with
  | none => .done false
  | some σ => S.verify x m σ

/-- Verification from a public key and a signature supplied as two byte strings. -/
def verifyBytes {M : Type} (pk : Bytes) (m : M) (b : Bytes) :
    Query (S.Curve × M) S.Challenge Bool :=
  match I.readKey pk with
  | none => .done false
  | some x => I.verify x m b

theorem verifyBytes_key {M : Type} (x : S.Key) (m : M) (b : Bytes) :
    I.verifyBytes (I.key x) m b = I.verify x m b := by
  rw [verifyBytes, (I.readKey_iff _ _).mpr rfl]

/-- The wire wrapper preserves every signing-to-verification trace. -/
theorem trace {M : Type} (x : S.Key) (w : S.Secret) (m : M) :
    (S.sign x w m >>= fun σ => I.verify x m (I.encode σ)) =
      (S.sign x w m >>= S.verify x m) := by
  change (S.sign x w m).bind _ = (S.sign x w m).bind _
  simp only [Suite.sign, Query.bind, verify, I.pack]

/-- The existing arithmetic correctness premise suffices for the wire game. -/
theorem sign_correct {M : Type} (correct : S.Correct) (k : S.Key × S.Secret)
    (hk : k ∈ S.keygen.support) (m : M) (H : S.Curve × M → S.Challenge) :
    ((S.sign k.1 k.2 m >>= fun σ => I.verify k.1 m (I.encode σ)).run H) = PMF.pure true := by
  rw [I.trace]
  exact S.sign_correct correct k hk m H

/-- Correctness with both the public key and signature serialized. -/
theorem verifyBytes_correct {M : Type} (correct : S.Correct) (k : S.Key × S.Secret)
    (hk : k ∈ S.keygen.support) (m : M) (H : S.Curve × M → S.Challenge) :
    ((S.sign k.1 k.2 m >>= fun σ =>
      I.verifyBytes (I.key k.1) m (I.encode σ)).run H) = PMF.pure true := by
  simp only [I.verifyBytes_key]
  exact I.sign_correct correct k hk m H

end
end Interface
end SQIsign.Wire
