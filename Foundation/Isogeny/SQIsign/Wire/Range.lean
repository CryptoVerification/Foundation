module

public import Foundation.Isogeny.SQIsign.Wire.Signature

/-!
# End-to-end rejection of out-of-range fields

Theorems include arbitrary suffixes. A malformed high byte cannot be
absorbed by a neighboring field, even if the total length is correct.
-/

@[expose] public section

namespace SQIsign.Wire

namespace Codec

variable {X Y : Type} {C : Codec X} {D : Codec Y} {r : Bytes}

theorem first (h : C.read r = none) : (C.pair D).read r = none := by
  simp [pair, h]

theorem second (x : X) (h : D.read r = none) :
    (C.pair D).read (C.write x ++ r) = none := by
  simp [pair, C.read_write, h]

theorem via_none {e : Y ≃ X} (h : C.read r = none) : (C.via e).read r = none := by
  simp [via, h]

end Codec

variable (P : Parameters)

theorem reject_real (v : Nat) (r : Bytes) (lo : P.p ≤ v) (hi : v < 256 ^ fieldBytes P.p) :
    decode P (little (fieldBytes P.p) v ++ r) = none := by
  apply reject_read
  exact Codec.via_none (Codec.first (Codec.first (reject_range _ _ _ v r lo hi)))

theorem reject_imaginary (a : Fin P.p) (v : Nat) (r : Bytes)
    (lo : P.p ≤ v) (hi : v < 256 ^ fieldBytes P.p) :
    decode P ((field P.p).write a ++ (little (fieldBytes P.p) v ++ r)) = none := by
  apply reject_read
  exact Codec.via_none (Codec.first (Codec.second a (reject_range _ _ _ v r lo hi)))

/-- Concatenation of correctly encoded entries before an offending word. -/
def prefixWords {w : Nat} (xs : List (BitVec w)) : Bytes := xs.flatMap (word w).write

private theorem reject_word (w v : Nat) (r : Bytes)
    (lo : 2 ^ w ≤ v) (hi : v < 256 ^ octets w) :
    (word w).read (little (octets w) v ++ r) = none :=
  Codec.via_none (reject_range _ _ _ _ _ lo hi)

private theorem reject_entry {w : Nat} (xs : List (BitVec w)) (pos : xs.length < 4)
    (v : Nat) (r : Bytes) (lo : 2 ^ w ≤ v) (hi : v < 256 ^ octets w) :
    (matrix w).read (prefixWords xs ++ (little (octets w) v ++ r)) = none := by
  have bad := reject_word w v r lo hi
  apply Codec.via_none
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  · exact Codec.first bad
  · simp only [prefixWords, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Codec.second a (Codec.first bad)
  · simp only [prefixWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    exact Codec.second a (Codec.second b (Codec.first bad))
  · simp only [prefixWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    exact Codec.second a (Codec.second b (Codec.second c bad))
  · simp at pos; omega

/-- Step 3 of Algorithm 3.24 at *any* of the four matrix positions. -/
theorem reject_matrix (aux : Coefficient P) (xs : List (BitVec (P.exponent + 2)))
    (pos : xs.length < 4) (v : Nat) (r : Bytes)
    (lo : 2 ^ (P.exponent + 2) ≤ v) (hi : v < 256 ^ octets (P.exponent + 2)) :
    decode P ((coefficient P).write aux ++
      (prefixWords xs ++ (little (octets (P.exponent + 2)) v ++ r))) = none := by
  apply reject_read
  exact Codec.via_none (Codec.second aux (Codec.first (reject_entry xs pos v r lo hi)))

end SQIsign.Wire
