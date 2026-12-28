module

public import Foundation.Machine.Basic

/-!
# Blank-terminated packets on tape

Callers and services agree on a single layout. The head points to the first bit, or to
the delimiter for an empty packet. The left context and the cells after the delimiter
stay in the representation.
-/

@[expose] public section

namespace Machine.Tape

/-- Load a packet and its delimiter, optionally retaining data on either side. -/
def ofPacket (bits : List Bool) (left : List (Option Bool) := [])
    (tail : List (Option Bool) := []) : Tape :=
  ofCells (bits.map some ++ none :: tail) left

theorem ofPacket_cons (left : List (Option Bool)) (bit : Bool) (bits : List Bool)
    (tail : List (Option Bool)) :
    ofPacket (bit :: bits) left tail =
      { left, current := some bit, right := bits.map some ++ none :: tail } := rfl

/-- The represented cells at and to the right of the head include the first delimiter. -/
theorem ofPacket_layout (bits : List Bool) (left tail : List (Option Bool)) :
    (ofPacket bits left tail).current :: (ofPacket bits left tail).right =
      bits.map some ++ none :: tail := by
  cases bits <;> rfl

/-- Position the head by advancing from the blank immediately before the packet. -/
theorem ofPacket_eq_moveRight (bits : List Bool) (left tail : List (Option Bool)) :
    ofPacket bits left tail =
      { ({ right := bits.map some ++ none :: tail } : Tape).moveRight with left } :=
  ofCells_eq_moveRight _ _

/-- With no surrounding data, reading the tape returns precisely the packet. -/
theorem bits_ofPacket (packet : List Bool) : (ofPacket packet).bits = packet := by
  cases packet <;> simp [ofPacket, ofCells, bits]

/-- Count both contexts and the one cell occupied by the delimiter. -/
theorem cells_ofPacket (packet : List Bool) (left tail : List (Option Bool)) :
    (ofPacket packet left tail).cells = left.length + packet.length + tail.length + 1 := by
  cases packet <;> simp [ofPacket, ofCells, cells] <;> omega

theorem cells_ofPacket_empty (packet : List Bool) :
    (ofPacket packet).cells = packet.length + 1 := by
  simpa only [List.length_nil, Nat.zero_add, Nat.add_zero] using cells_ofPacket packet [] []

private theorem terminated_injective (first second : List Bool)
    (firstTail secondTail : List (Option Bool))
    (h : first.map some ++ none :: firstTail = second.map some ++ none :: secondTail) :
    first = second ∧ firstTail = secondTail := by
  induction first generalizing second with
  | nil => cases second <;> simp_all
  | cons bit first ih =>
      cases second with
      | nil => simp at h
      | cons other second =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
          obtain ⟨he, ht⟩ := h
          obtain ⟨hb, hs⟩ := ih second ht
          exact ⟨by rw [he, hb], hs⟩

/-- The head and the remaining cells uniquely determine the packet and its suffix. -/
theorem ofPacket_injective {first second : List Bool}
    {left firstTail secondTail : List (Option Bool)}
    (h : ofPacket first left firstTail = ofPacket second left secondTail) :
    first = second ∧ firstTail = secondTail := by
  apply terminated_injective
  rw [← ofPacket_layout first left, ← ofPacket_layout second left, h]

end Machine.Tape
