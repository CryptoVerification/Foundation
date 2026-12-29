module

public import Foundation.Isogeny.SQIsign.Wire.Signature

/-!
# Algorithm 3.10

A scan for the first entry distinguishable from its own additive inverse
implements the abstract lexicographic comparison used in `normalize`.
-/

@[expose] public section

namespace SQIsign.Wire

variable {w : Nat}

/-- Keep the input sign for a small first non-fixed entry or a complete tie. -/
def keep : List (BitVec (w + 1)) → Bool
  | [] => true
  | a :: t =>
    if 0 < a.toNat ∧ a.toNat < 2 ^ w then true
    else if 2 ^ w < a.toNat then false else keep t

theorem keep_iff (t : List (BitVec (w + 1))) :
    keep t = true ↔ t.map BitVec.toNat ≤ t.map (fun a => (-a).toNat) := by
  induction t with
  | nil => simp [keep]
  | cons a t ih =>
    rw [keep, List.map_cons, List.map_cons, ← not_lt, List.cons_lt_cons_iff, BitVec.toNat_neg]
    rw [← not_lt] at ih
    by_cases hz : a.toNat = 0
    · simpa [hz] using ih
    have ha := a.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [pow_succ] at ha ⊢
    split
    · rename_i h
      exact iff_of_true rfl (by omega)
    split
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      omega
    · have he : a.toNat = 2 ^ w * 2 - a.toNat := by omega
      rw [← he]
      simpa using ih

/-- Algorithm 3.10, in row-major order. -/
def normalizeRows (m : Matrix (w + 1)) : Matrix (w + 1) :=
  if keep (List.ofFn m) then m else fun i => -m i

theorem normalizeRows_eq (m : Matrix (w + 1)) : normalizeRows m = normalize m := by
  simp only [normalizeRows, keep_iff, List.map_ofFn, Function.comp_def, normalize]

/-- A fixed out-of-normal-form matrix for representing a decoding failure. -/
def invalidMatrix (e : Nat) : Matrix (e + 2) := fun _ => -1

theorem invalidMatrix_ne (e : Nat) : normalize (invalidMatrix e) ≠ invalidMatrix e := by
  have h : 1 < 2 ^ (e + 1) := Nat.one_lt_two_pow (by omega)
  have one : (1 : BitVec (e + 2)).toNat = 1 := BitVec.toNat_one (by omega)
  have hp : 2 ^ (e + 1) < (-1 : BitVec (e + 2)).toNat := by
    rw [BitVec.toNat_neg, one, pow_succ _ (e + 1), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs : keep (List.ofFn (invalidMatrix e)) = false := by
    unfold invalidMatrix
    rw [List.ofFn_succ, keep, if_neg (fun a => (not_lt_of_ge hp.le) a.2), if_pos hp]
  rw [← normalizeRows_eq, normalizeRows, hs, if_neg (by decide)]
  intro he
  have he' := congrArg BitVec.toNat (congrFun he 0)
  simp only [invalidMatrix, BitVec.neg_neg, one] at he'
  omega

end SQIsign.Wire
