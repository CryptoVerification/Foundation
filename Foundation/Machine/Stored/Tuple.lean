module

public import Foundation.Machine.Encoding

/-!
# Three fields on a machine tape

The first two fields are self-delimiting. The enclosing frame gives the length of the last field.
These functions describe tape layouts. The cost of writing the cells is accounted for by the
individual machine programs.
-/

@[expose] public section

namespace Machine.StoredTuple

open FiniteBitEncoding

/-- The three payloads in their physical order on the tape. -/
def bits (first second last : List Bool) : List Bool :=
  delimit first ++ delimit second ++ last

/-- The tape layout is exactly the product encoding of three values. -/
theorem triple_encode {α : Type*} (E : FiniteBitEncoding α) (x y z : α) :
    E.triple.encode (x, y, z) = bits (E.encode x) (E.encode y) (E.encode z) := by
  simp only [bits, triple, prod, List.append_assoc]

theorem length_pos (first second last : List Bool) : 0 < (bits first second last).length := by
  simp [bits]

/-- The portion left after reading the first bit of the unary frame header. -/
def frameTail (first second last : List Bool) : List Bool :=
  let payload := bits first second last
  List.replicate (payload.length - 1) true ++ false :: payload

theorem frame_eq (first second last : List Bool) :
    frame (bits first second last) = true :: frameTail first second last := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (length_pos first second last).ne'
  simp only [frame, frameTail, hn, Nat.succ_eq_add_one, Nat.add_sub_cancel,
    List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append]

/-- The full input with the public parameter and instance in front of a framed tuple. -/
def input (n : Nat) (instanceBits first second last : List Bool) : List Bool :=
  encodeSecurityParameter n ++ frame instanceBits ++ frame (bits first second last)

end Machine.StoredTuple
