module

public import Foundation.Machine.TapeEquivalence

/-!
# Blank padding on tapes

Retain arbitrary finite blank padding while comparing the represented
cells. These are layout proofs; they execute no allocation or normalization.
-/

public section

namespace Machine.Tape

/-- Dropping a prefix translates the read index by the length of the prefix. -/
theorem getD_drop (cells : List (Option Bool)) (count i : Nat) :
    (cells.drop count).getD i none = cells.getD (count + i) none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A segment containing only blanks reads as blank even past its end. -/
theorem getD_blank (cells : List (Option Bool)) (blank : ∀ cell ∈ cells, cell = none)
    (index : Nat) :
    cells.getD index none = none := by
  induction cells generalizing index with
  | nil => simp
  | cons cell rest ih =>
      have hCell := blank cell (by simp)
      have hRest : ∀ c ∈ rest, c = none := fun c h => blank c (by simp [h])
      cases index with
      | zero => exact hCell
      | succ index => simpa only [List.getD_cons_succ] using ih hRest index

/-- Reading a tape padded entirely with blanks always returns a blank. -/
theorem getD_replicate_none (count i : Nat) :
    (List.replicate count (none : Option Bool)).getD i none = none :=
  getD_blank _ (fun _ h => (List.mem_replicate.mp h).2) i

/-- Extra blanks beyond the represented cells cannot change a read. -/
theorem getD_append_blank (front padding : List (Option Bool))
    (blank : ∀ cell ∈ padding, cell = none) (index : Nat) :
    (front ++ padding).getD index none = front.getD index none := by
  induction front generalizing index with
  | nil => simpa using getD_blank padding blank index
  | cons cell rest ih =>
      cases index with
      | zero => rfl
      | succ index => simpa only [List.cons_append, List.getD_cons_succ] using ih index

/-- Reading with a blank default is unchanged by one trailing blank. -/
theorem getD_append_none (cells : List (Option Bool)) (i : Nat) :
    (cells ++ [none]).getD i none = cells.getD i none :=
  getD_append_blank cells [none] (by simp) i

/-- Reading with a blank default is unchanged by any number of trailing blanks. -/
theorem getD_append_replicate_none (cells : List (Option Bool)) (blanks i : Nat) :
    (cells ++ List.replicate blanks none).getD i none = cells.getD i none :=
  getD_append_blank cells _ (by
    intro cell h
    exact (List.mem_replicate.mp h).2) i

/-- Appending a blank segment preserves the right side of a tape. -/
theorem append_right_blank_equivalent (tape : Tape) (padding : List (Option Bool))
    (blank : ∀ cell ∈ padding, cell = none) :
    ({tape with right := tape.right ++ padding} : Tape).Equivalent tape :=
  ⟨rfl, fun _ => rfl, getD_append_blank tape.right padding blank⟩

/-- Appending a blank segment preserves the left side of a tape. -/
theorem append_left_blank_equivalent (tape : Tape) (padding : List (Option Bool))
    (blank : ∀ cell ∈ padding, cell = none) :
    ({tape with left := tape.left ++ padding} : Tape).Equivalent tape :=
  ⟨rfl, getD_append_blank tape.left padding blank, fun _ => rfl⟩

/-- A tape represents the same cells after adding any number of blanks on the left. -/
theorem pad_left (tape : Tape) (count : Nat) :
    ({ tape with left := tape.left ++ List.replicate count none } : Tape).Equivalent tape :=
  ⟨rfl, getD_append_replicate_none tape.left count, fun _ => rfl⟩

/-- A tape represents the same cells after adding any number of blanks on the right. -/
theorem pad_right (tape : Tape) (count : Nat) :
    ({ tape with right := tape.right ++ List.replicate count none } : Tape).Equivalent tape :=
  ⟨rfl, fun _ => rfl, getD_append_replicate_none tape.right count⟩

/-- Move the head left to a marked cell, preserving all cells crossed on the way. -/
theorem iterate_moveLeft_prefix (cells : List (Option Bool)) (marker : Option Bool)
    (before right : List (Option Bool)) (current : Option Bool) :
    (moveLeft^[cells.length + 1])
      { left := cells ++ marker :: before, current, right } =
      { left := before, current := marker, right := cells.reverse ++ current :: right } := by
  induction cells generalizing current right with
  | nil => rfl
  | cons cell rest ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simpa [moveLeft, List.reverse_cons, List.append_assoc] using ih (current :: right) cell

/-- Rewinding past a bitstring restores its exact layout if the next cell holds a bit. -/
theorem iterate_moveLeft_ofBits_cons (bits : List Bool) (next : Bool) (tail : List Bool)
    (before : List (Option Bool)) :
    (moveLeft^[bits.length]) { ofBits (next :: tail) with
      left := bits.reverse.map some ++ before } =
      { ofBits (bits ++ next :: tail) with left := before } := by
  cases bits with
  | nil => rfl
  | cons bit rest =>
      simpa [ofBits, List.reverse_cons, List.map_append, List.append_assoc] using
        iterate_moveLeft_prefix (rest.reverse.map some) (some bit) before
          (tail.map some) (some next)

/-- Rewinding a consumed bitstring restores its contents, even at the blank end of the tape. -/
theorem iterate_moveLeft_ofBits (bits tail : List Bool) (before : List (Option Bool)) :
    ((moveLeft^[bits.length]) { ofBits tail with
      left := bits.reverse.map some ++ before }).Equivalent
      { ofBits (bits ++ tail) with left := before } := by
  cases tail with
  | cons bit rest =>
      rw [iterate_moveLeft_ofBits_cons]
      exact Equivalent.refl _
  | nil =>
      cases bits with
      | nil => exact Equivalent.refl _
      | cons bit rest =>
          have h :
              (moveLeft^[(bit :: rest).length])
                { ofBits [] with left := (bit :: rest).reverse.map some ++ before } =
                { left := before, current := some bit, right := rest.map some ++ [none] } := by
            simpa [ofBits, List.reverse_cons, List.map_append, List.append_assoc] using
              iterate_moveLeft_prefix (rest.reverse.map some) (some bit) before [] none
          rw [h]
          refine ⟨rfl, fun _ => rfl, ?_⟩
          intro i
          simpa [ofBits] using getD_append_none (rest.map some) i

end Machine.Tape
