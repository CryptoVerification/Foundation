module

public import Foundation.SQIsign.Protocol

/-!
# Composable fixed-width octet encodings

A successful prefix parser accounts for *all* consumed bytes and returns the
unconsumed suffix. The top-level decoder additionally rejects trailing bytes.
-/

@[expose] public section

namespace SQIsign.Wire

/-- Ordered octets, including any required high-order zero bytes. -/
abbrev Bytes := List UInt8

/-- Exact partial codec for a fixed-width field. -/
structure Codec (X : Type) where
  /-- Octets consumed by a successful parse. -/
  size : Nat
  /-- Serialize a typed field. -/
  write : X → Bytes
  /-- Read a field, retaining the rest of the input. -/
  read : Bytes → Option (X × Bytes)
  /-- The width is independent of the value. -/
  length : ∀ x, (write x).length = size
  /-- Reading is a left inverse, including in a larger message. -/
  read_write : ∀ x r, read (write x ++ r) = some (x, r)
  /-- No alternate encoding is accepted. -/
  write_read : ∀ b x r, read b = some (x, r) → write x ++ r = b

namespace Codec

variable {X Y : Type} (C : Codec X)

/-- Decode a complete message. -/
def decode (b : Bytes) : Option X :=
  match C.read b with
  | some (x, []) => some x
  | _ => none

theorem decode_iff (b : Bytes) (x : X) : C.decode b = some x ↔ C.write x = b := by
  constructor
  · unfold decode
    split
    · next y h =>
      rintro e
      cases Option.some.inj e
      simpa using C.write_read b _ [] h
    · simp
  · rintro rfl
    have h := C.read_write x []
    simp only [List.append_nil] at h
    rw [decode, h]

@[simp] theorem roundtrip (x : X) : C.decode (C.write x) = some x :=
  (C.decode_iff _ _).mpr rfl

theorem reject_length {b : Bytes} (h : b.length ≠ C.size) : C.decode b = none := by
  cases e : C.decode b with
  | none => rfl
  | some x => exact (h (((C.decode_iff b x).mp e).symm ▸ C.length x)).elim

theorem injective : Function.Injective C.write := by
  intro x y eq
  exact Option.some.inj ((C.roundtrip x).symm.trans ((congrArg C.decode eq).trans
    (C.roundtrip y)))

/-- Sequence two fields in wire order. -/
def pair (D : Codec Y) : Codec (X × Y) where
  size := C.size + D.size
  write := fun z => C.write z.1 ++ D.write z.2
  read := fun b => do
    let (x, r) ← C.read b
    let (y, s) ← D.read r
    return ((x, y), s)
  length := by intro z; simp [C.length, D.length]
  read_write := by
    rintro ⟨x, y⟩ r
    simp [List.append_assoc, C.read_write, D.read_write]
  write_read := by
    rintro b ⟨x, y⟩ r h
    cases e : C.read b with
    | none => simp [e] at h
    | some z =>
      cases f : D.read z.2 with
      | none => simp [e, f] at h
      | some w =>
        simp [e, f] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        rw [List.append_assoc, D.write_read _ _ _ f, C.write_read _ _ _ e]

/-- Reorganize the typed fields, leaving the bytes unchanged. -/
def via (e : Y ≃ X) : Codec Y where
  size := C.size
  write := fun y => C.write (e y)
  read := fun b => (C.read b).map fun z => (e.symm z.1, z.2)
  length := fun y => C.length (e y)
  read_write := by intro y r; simp [C.read_write]
  write_read := by
    intro b y r h
    obtain ⟨⟨x, s⟩, hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [e.apply_symm_apply]
    exact C.write_read _ _ _ hx

end Codec
end SQIsign.Wire
