module

public import Foundation.Isogeny.SQIsign.Wire.Integer
import Mathlib.Tactic.FinCases

/-!
# SQIsign v3.0, Chapter 6 field order

The typed game stores the challenge first. The transmitted fields begin with
the auxiliary coefficient, followed by four entries in row-major order,
then the challenge, then auxiliary and challenge basis hints.
-/

@[expose] public section

namespace SQIsign.Wire

/-- Real part followed by imaginary part of a Montgomery coefficient. -/
abbrev Coefficient (P : Parameters) := Fin P.p × Fin P.p

/-- One low-order flag and a seven-bit counter. -/
abbrev Hint := Bool × Fin 128

/-- The packed byte is hA + 2h. -/
def hintValue (h : Hint) : Fin 256 :=
  ⟨h.1.toNat + 2 * h.2.val, by
    have := h.2.isLt
    cases h.1 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

/-- Unpack both components. All 256 octets represent a syntactic hint. -/
def unpack (v : Fin 256) : Hint :=
  (decide (v.val % 2 = 1), ⟨v.val / 2, by omega⟩)

@[simp] theorem unpack_hint (h : Hint) : unpack (hintValue h) = h := by
  rcases h with ⟨b, i⟩
  cases b <;> apply Prod.ext
  all_goals simp [unpack, hintValue, Fin.ext_iff] <;> omega

@[simp] theorem hint_unpack (v : Fin 256) : hintValue (unpack v) = v := by
  apply Fin.ext
  simp [hintValue, unpack]
  by_cases h : v.val % 2 = 1 <;> simp [h] <;> omega

/-- A single hint byte. -/
def hint : Codec Hint :=
  (bounded 1 256 (by decide)).via ⟨hintValue, unpack, unpack_hint, hint_unpack⟩

/-- The four coefficients a,b,c,d in order. -/
def entries (w : Nat) :
    SQIsign.Matrix w ≃ BitVec w × BitVec w × BitVec w × BitVec w where
  toFun := fun m => (m 0, m 1, m 2, m 3)
  invFun := fun z i => if i = 0 then z.1 else if i = 1 then z.2.1 else
    if i = 2 then z.2.2.1 else z.2.2.2
  left_inv := by intro m; funext i; fin_cases i <;> rfl
  right_inv := by intro z; rfl

/-- Matrix serialization uses *separately* rounded widths. -/
def matrix (w : Nat) : Codec (SQIsign.Matrix w) :=
  let u := word w
  (u.pair (u.pair (u.pair u))).via (entries w)

variable (P : Parameters)

/-- Two independently range-checked coordinates. -/
def coefficient : Codec (Coefficient P) := (field P.p).pair (field P.p)

/-- Typed public key at the wire boundary. -/
abbrev Key := Coefficient P × Hint

/-- Public coefficient followed by one basis hint. -/
def publicKey : Codec (Key P) := (coefficient P).pair hint

/-- Response fields at the precision prescribed by Algorithm 3.24. -/
abbrev Body := Payload (Coefficient P) Hint P.exponent

/-- Signature using the existing typed payload and challenge. -/
abbrev Signature := BitVec P.bits × Body P

/-- Permute the typed fields into the order of Chapter 6. -/
def fields : Signature P ≃ Coefficient P × SQIsign.Matrix (P.exponent + 2) ×
    BitVec P.bits × Hint × Hint where
  toFun := fun σ => (σ.2.aux, σ.2.matrix, σ.1, σ.2.auxHint, σ.2.challengeHint)
  invFun := fun z => (z.2.2.1, ⟨z.1, z.2.1, z.2.2.2.1, z.2.2.2.2⟩)
  left_inv := by intro σ; rfl
  right_inv := by intro z; rfl

/-- Structural codec. The top-level decoder also checks the global matrix sign. -/
def raw : Codec (Signature P) :=
  ((coefficient P).pair ((matrix (P.exponent + 2)).pair
    ((word P.bits).pair (hint.pair hint)))).via (fields P)

/-- Number of public-key bytes. -/
def publicKeyBytes := 2 * fieldBytes P.p + 1

/-- Number of signature bytes. -/
def signatureBytes :=
  2 * fieldBytes P.p + 4 * octets (P.exponent + 2) + octets P.bits + 2

theorem key_length (x : Key P) :
    ((publicKey P).write x).length = publicKeyBytes P := by
  rw [Codec.length]
  change fieldBytes P.p + fieldBytes P.p + 1 = _
  unfold publicKeyBytes
  omega

theorem raw_size : (raw P).size = signatureBytes P := by
  let w := octets (P.exponent + 2)
  change fieldBytes P.p + fieldBytes P.p + (w + (w + (w + w)) +
    (octets P.bits + (1 + 1))) = _
  unfold signatureBytes
  omega

end SQIsign.Wire
