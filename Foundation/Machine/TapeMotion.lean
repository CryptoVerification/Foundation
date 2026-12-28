module

public import Foundation.Machine.BlankPadding
public import Foundation.Machine.Packet

/-!
# Scanning finite tape segments

Crossing a field moves its cells into the reversed left context. To recover the exact
original representation on a leftward scan, keep at least one cell after the field.
Otherwise moving right would introduce an implicit blank.
-/

public section

namespace Machine.Tape

theorem moveRight_ofCells (cell : Option Bool) (rest before : List (Option Bool)) :
    (ofCells (cell :: rest) before).moveRight = ofCells rest (cell :: before) := by
  cases rest <;> rfl

theorem moveLeft_ofCells (cell : Option Bool) (rest before : List (Option Bool))
    (hRest : rest ≠ []) :
    (ofCells rest (cell :: before)).moveLeft = ofCells (cell :: rest) before := by
  cases rest with
  | nil => exact False.elim (hRest rfl)
  | cons => rfl

theorem iterate_moveRight_ofCells (before rest field : List (Option Bool)) :
    (moveRight^[field.length]) (ofCells (field ++ rest) before) =
      ofCells rest (field.reverse ++ before) := by
  induction field generalizing before with
  | nil => simp
  | cons cell field ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, moveRight_ofCells, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem iterate_moveLeft_ofCells (before rest field : List (Option Bool)) (hRest : rest ≠ []) :
    (moveLeft^[field.length]) (ofCells rest (field.reverse ++ before)) =
      ofCells (field ++ rest) before := by
  induction field using List.reverseRecOn generalizing rest with
  | nil => simp
  | append_singleton field cell ih =>
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
      moveLeft_ofCells _ _ _ hRest, ih _ (by simp)]
    simp [List.append_assoc]

theorem iterate_moveRight_bits (before rest : List (Option Bool)) (bits : List Bool) :
    (moveRight^[bits.length]) (ofCells (bits.map some ++ rest) before) =
      ofCells rest (bits.reverse.map some ++ before) := by
  simpa only [List.length_map, List.map_reverse] using
    iterate_moveRight_ofCells before rest (bits.map some)

theorem iterate_moveLeft_bits (before rest : List (Option Bool)) (bits : List Bool)
    (hRest : rest ≠ []) :
    (moveLeft^[bits.length]) (ofCells rest (bits.reverse.map some ++ before)) =
      ofCells (bits.map some ++ rest) before := by
  simpa only [List.length_map, List.map_reverse] using
    iterate_moveLeft_ofCells before rest (bits.map some) hRest

/-- At the start of a packet, the separator and subsequent blanks do not change any read. -/
theorem ofPacket_equivalent (bits : List Bool) (left : List (Option Bool)) (blanks : Nat := 0) :
    (ofPacket bits left (List.replicate blanks none)).Equivalent { ofBits bits with left } := by
  cases bits with
  | nil => exact pad_right { left } blanks
  | cons bit rest =>
      exact pad_right { left, current := some bit, right := rest.map some } (blanks + 1)

end Machine.Tape
