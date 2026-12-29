module

public import Foundation.Isogeny.SQIsign.Wire.Sizes
public import Foundation.Probability.Events

/-!
# The λ-bit hash answer and Algorithm 3.4

Every byte string of length λ/8 corresponds to exactly one λ-bit challenge
when λ is byte-aligned. Thus no padding convention biases a fresh ROM reply.
-/

@[expose] public section

namespace SQIsign.Wire

open Foundation.Probability

/-- Evaluate the full byte array as a non-negative little-endian integer. -/
def bytesToInt : Bytes → Nat
  | [] => 0
  | a :: t => a.toNat + 256 * bytesToInt t

theorem bytesToInt_lt (b : Bytes) : bytesToInt b < 256 ^ b.length := by
  induction b with
  | nil => decide
  | cons a t ih =>
    rw [bytesToInt, List.length_cons, pow_succ]
    have : a.toNat < 256 := a.toNat_lt
    omega

theorem readLE_value (b : Bytes) : readLE b.length b = some (bytesToInt b, []) := by
  induction b with
  | nil => rfl
  | cons a t ih => rw [List.length_cons, readLE, ih]; rfl

/-- Exact string length of a byte-aligned hash answer. -/
abbrev Output (w : Nat) := { b : Bytes // b.length = w / 8 }

variable (w : Nat)

theorem output_length (aligned : 8 ∣ w) (c : BitVec w) :
    ((word w).write c).length = w / 8 := by
  rw [Codec.length]
  change octets w = _
  unfold octets
  omega

/-- Explicit inverse of the on-wire challenge representation. -/
def outputEquiv (aligned : 8 ∣ w) : BitVec w ≃ Output w where
  toFun c := ⟨(word w).write c, output_length w aligned c⟩
  invFun b := BitVec.ofNat w (bytesToInt b.val)
  left_inv := by
    intro c
    have e := readLE_value ((word w).write c)
    rw [Codec.length] at e
    change readLE (octets w) (little (octets w) c.toNat) = _ at e
    have r := read_little (octets w) c.toNat [] (c.isLt.trans_le (capacity w))
    rw [List.append_nil] at r
    rw [r] at e
    dsimp only
    rw [← (Prod.mk.inj (Option.some.inj e)).1]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt c.isLt)
  right_inv := by
    intro b
    apply Subtype.ext
    change little (octets w) (BitVec.ofNat w (bytesToInt b.val)).toNat = b.val
    have count : b.val.length = octets w := by rw [b.property]; unfold octets; omega
    have fit := bytesToInt_lt b.val
    rw [b.property, show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul,
      Nat.mul_div_cancel' aligned] at fit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, ← count]
    exact (List.append_nil _).symm.trans (little_read _ _ _ _ (readLE_value b.val))

theorem output_alignment : 8 ∣ levelI.bits ∧ 8 ∣ levelIII.bits ∧ 8 ∣ levelV.bits := by
  decide +kernel

/-- A fresh uniform bit challenge induces exactly the uniform law on fixed-width bytes. -/
theorem output_uniform (aligned : 8 ∣ w) :
    letI := Fintype.ofEquiv (BitVec w) (outputEquiv w aligned)
    letI : Nonempty (Output w) := ⟨outputEquiv w aligned 0⟩
    (uniform (BitVec w)).map (word w).write = (uniform (Output w)).map Subtype.val := by
  let := Fintype.ofEquiv (BitVec w) (outputEquiv w aligned)
  let : Nonempty (Output w) := ⟨outputEquiv w aligned 0⟩
  rw [← uniform_map_equiv (outputEquiv w aligned), PMF.map_comp]
  rfl

end SQIsign.Wire
