module

public import Mathlib.Data.List.OfFn

/-!
# Fixed-width bitstrings

Fixed-length bitstrings and their list encoding.
-/

@[expose] public section

namespace Foundation

/-- A bitstring indexed by its positions, with its width fixed in the type. -/
abbrev Bits (length : Nat) := Fin length → Bool

namespace Bits

/-- Take the exclusive or of two equal-width bitstrings at each position. -/
def xor {length : Nat} (x y : Bits length) : Bits length := fun i => Bool.xor (x i) (y i)

/-- List the bits in increasing order of their indices. -/
def toList {length : Nat} (x : Bits length) : List Bool := List.ofFn x

@[simp] theorem length_toList {length : Nat} (x : Bits length) : x.toList.length = length := by
  simp [toList]

@[simp] theorem xor_self_cancel {length : Nat} (key message : Bits length) :
    xor key (xor key message) = message := by
  funext i
  simp only [xor]
  cases key i <;> cases message i <;> rfl

@[simp] theorem xor_comm {length : Nat} (x y : Bits length) : xor x y = xor y x := by
  funext i
  simp only [xor]
  cases x i <;> cases y i <;> rfl

/-- Masking by a fixed message permutes the entire key space. -/
def xorEquiv {length : Nat} (message : Bits length) : Bits length ≃ Bits length where
  toFun := xor message
  invFun := xor message
  left_inv := xor_self_cancel message
  right_inv := xor_self_cancel message

/-- Pairwise XOR on lists, ending when either list runs out. -/
def xorList : List Bool → List Bool → List Bool
  | key :: keys, message :: messages => Bool.xor key message :: xorList keys messages
  | _, _ => []

theorem toList_xor {length : Nat} (key message : Bits length) :
    (xor key message).toList = xorList key.toList message.toList := by
  induction length with
  | zero => simp [toList, xorList]
  | succ length ih =>
      simp only [toList, List.ofFn_succ, xor, xorList]
      exact congrArg (Bool.xor (key 0) (message 0) :: ·)
        (ih (fun i => key i.succ) (fun i => message i.succ))

theorem xorList_length_right (key message : List Bool) (hLength : key.length = message.length) :
    (xorList key message).length = message.length := by
  induction key generalizing message with
  | nil => have hm := List.length_eq_zero_iff.mp hLength.symm; subst message; rfl
  | cons bit rest ih =>
      cases message with
      | nil => simp at hLength
      | cons m messages =>
          simp only [xorList, List.length_cons, ih messages (by simpa using hLength)]

theorem xorList_length_left (key message : List Bool) (h : key.length = message.length) :
    (xorList key message).length = key.length :=
  (xorList_length_right key message h).trans h.symm

end Bits
end Foundation
