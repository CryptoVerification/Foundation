module

public import Foundation.Isogeny.SQIsign.Wire.HashInput
public import Foundation.Isogeny.SQIsign.Wire.Quantum

/-!
# Finite byte registers for coherent hash requests

The address register accommodates *every* string up to the prescribed
length. This includes all prefixes and all unrelated addresses of that size.
-/

@[expose] public section

namespace SQIsign.Wire

open scoped Classical
noncomputable section

/-- Variable-length byte strings with a public length bound. -/
def Block (n : Nat) := {b : Bytes // b.length ≤ n}

namespace Block

variable {n : Nat}

/-- Projection preserving the actual length, including trailing zeros. -/
def bytes (b : Block n) : Bytes := b.val

theorem length (b : Block n) : b.bytes.length ≤ n := b.property

/-- A slot is missing precisely when its index exceeds the actual length. -/
def padded (b : Block n) (i : Fin n) : Option (Fin 256) :=
  (b.bytes[i.val]?).map UInt8.toFin

theorem padded_injective : Function.Injective (@padded n) := by
  intro b c eq
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have e := congrArg (Option.map UInt8.ofFin) (congrFun eq ⟨i, hi⟩)
    simpa [padded, Option.map_map, Function.comp_def, bytes] using e
  · change b.bytes[i]? = c.bytes[i]?
    rw [List.getElem?_eq_none (b.length.trans (le_of_not_gt hi)),
      List.getElem?_eq_none (c.length.trans (le_of_not_gt hi))]

instance (n : Nat) : Fintype (Block n) := Fintype.ofInjective padded padded_injective

end Block

/-- The exact width of the non-message prefix of Algorithm 3.3. -/
def prefixSize (P : Parameters) := 4 + 4 * fieldBytes P.p

/-- Coherent query register with room for every valid message. -/
abbrev Address (P : Parameters) (n : Nat) := Block (prefixSize P + n)

namespace Interface

variable {S : Suite} {n : Nat} (I : Interface S)

/-- Honest encoding into a finite register. -/
def location (x : S.Key) (i : S.Curve × Block n) : Address S.params n :=
  ⟨I.address x (i.1, i.2.bytes), by
    rw [address, hashInput_length]
    exact Nat.add_le_add_left i.2.length _⟩

theorem location_eq (x : S.Key) (a : S.Curve) (m : Block n) :
    (I.location x (a, m)).bytes = domain ++
      (I.key x ++ ((coefficient S.params).write (I.curve.put a) ++ m.bytes)) :=
  I.address_fields x a m.bytes

/-- The suffix is always a legal message, even for a malformed prefix. -/
def target (i : Address S.params n) : Block n :=
  ⟨i.bytes.drop (prefixSize S.params), by
    rw [List.length_drop]
    have := i.length
    omega⟩

theorem target_location (x : S.Key) (a : S.Curve) (m : Block n) :
    target (S := S) (I.location x (a, m)) = m := by
  apply Subtype.ext
  let pre := I.address x (a, [])
  have len : pre.length = prefixSize S.params := by
    unfold pre
    rw [address, hashInput_length]
    rfl
  have e : I.address x (a, m.bytes) = pre ++ m.bytes := by
    simp [pre, I.address_fields, List.append_assoc]
  change (I.address x (a, m.bytes)).drop (prefixSize S.params) = m.bytes
  rw [e, ← len, List.drop_left]

end Interface
end
end SQIsign.Wire
