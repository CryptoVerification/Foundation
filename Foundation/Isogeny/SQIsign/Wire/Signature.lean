module

public import Foundation.Isogeny.SQIsign.Wire.Fields

/-!
# Canonical signature parsing

The step-3 range tests are performed by the component codecs. The step-4
matrix check is a rejection test: it never changes an incoming matrix.
-/

@[expose] public section

namespace SQIsign.Wire

variable (P : Parameters)

/-- The matrix representative required by Algorithm 3.24. -/
def Canonical (σ : Signature P) := normalize σ.2.matrix = σ.2.matrix

instance (σ : Signature P) : Decidable (Canonical P σ) := by
  unfold Canonical
  infer_instance

/-- Write the supplied fields verbatim. Signers use the normalized payload. -/
def encode (σ : Signature P) := (raw P).write σ

/-- Check the full length, ranges and simultaneous matrix sign. -/
def decode (b : Bytes) : Option (Signature P) := do
  if b.length ≠ signatureBytes P then none else
    let σ ← (raw P).decode b
    if Canonical P σ then some σ else none

theorem length (σ : Signature P) : (encode P σ).length = signatureBytes P :=
  ((raw P).length σ).trans (raw_size P)

theorem reject_length {b : Bytes} (h : b.length ≠ signatureBytes P) :
    decode P b = none := by simp [decode, h]

/-- Exact characterization of the accepted language of the wire decoder. -/
theorem decode_iff (b : Bytes) (σ : Signature P) :
    decode P b = some σ ↔ encode P σ = b ∧ Canonical P σ := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · contradiction
    cases e : (raw P).decode b with
    | none => simp [e] at h
    | some τ =>
      simp only [e, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · next hc =>
        cases Option.some.inj h
        exact ⟨((raw P).decode_iff _ _).mp e, hc⟩
      · contradiction
  · rintro ⟨rfl, hc⟩
    rw [decode, if_neg (not_not.mpr (length P σ))]
    simp [encode, hc]

/-- Every accepted byte string is reproduced byte for byte. -/
theorem reencode {b : Bytes} {σ : Signature P} (h : decode P b = some σ) :
    encode P σ = b := ((decode_iff P b σ).mp h).1

/-- Every accepted signature is already normalized. -/
theorem canonical {b : Bytes} {σ : Signature P} (h : decode P b = some σ) :
    normalize σ.2.matrix = σ.2.matrix := ((decode_iff P b σ).mp h).2

/-- A canonical signature decodes without loss. -/
theorem roundtrip (σ : Signature P) (h : Canonical P σ) :
    decode P (encode P σ) = some σ :=
  (decode_iff P _ _).mpr ⟨rfl, h⟩

/-- No two byte strings can decode to the same signature. -/
theorem unique {b c : Bytes} {σ : Signature P} (h : decode P b = some σ)
    (g : decode P c = some σ) : b = c :=
  (reencode P h).symm.trans (reencode P g)

/-- A structurally valid but noncanonical matrix is rejected. -/
theorem reject_sign (σ : Signature P) (h : normalize σ.2.matrix ≠ σ.2.matrix) :
    decode P (encode P σ) = none := by
  rw [decode, if_neg (not_not.mpr (length P σ))]
  simp [encode, Canonical, h]

/-- A normalized payload built by a signer is always canonical. -/
theorem normalized (c : BitVec P.bits) (r : Body P) :
    let σ : Signature P := (c, {r with matrix := normalize r.matrix})
    decode P (encode P σ) = some σ :=
  roundtrip P _ (normalize_idem _)

/-- Reject any nonempty extension of a complete signature. -/
theorem trailing (σ : Signature P) (a : UInt8) (r : Bytes) :
    decode P (encode P σ ++ a :: r) = none :=
  reject_length P (by simp [length])

/-- If a structural prefix parser failed, the full decoder must reject. -/
theorem reject_read (b : Bytes) (h : (raw P).read b = none) : decode P b = none := by
  simp [decode, Codec.decode, h]

end SQIsign.Wire
