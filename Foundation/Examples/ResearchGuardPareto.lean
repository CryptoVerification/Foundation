module

public import Foundation.Crypto.Logic.Polygraph.ResearchGuardPareto
meta import Foundation.Crypto.Logic.Polygraph.ResearchGuardPareto

/-!
# Repeated thresholds, shared assumptions, and inverse design
-/

@[expose] public section

namespace Foundation.Examples.ResearchGuardPareto
open CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel

def separate : Batch Nat Nat where
  tasks := Finset.range 5
  live := ⟨0, by decide⟩
  size i := [3,3,5,7,10][i]?.getD 0
  guard := id

def shared : Batch Nat Nat :=
  { separate with guard := fun i => [0,1,0,2,2][i]?.getD 0 }

/-- Read both coordinates from the actual comparison cells. -/
def outcomes (B : Batch Nat Nat) : List (Nat × Nat) :=
  (List.range 6).map fun b =>
    let c := B.optimize b
    ((B.used c).card, B.peak c)

/-- info: [(0, 12), (1, 9), (2, 7), (3, 5), (3, 5), (5, 2)] -/
#guard_msgs in
#eval outcomes separate

/-- info: [(0, 12), (1, 7), (2, 5), (3, 2), (3, 2), (3, 2)] -/
#guard_msgs in
#eval outcomes shared

def curve (t : Nat) := if t < 2 then 4 else if t < 5 then 2 else if t < 6 then 1 else 0

theorem inverse (t : Nat) : (Batch.realize curve 6).cost (t+2) = curve t := by
  apply Batch.realize_cost _ _ _ (by decide)
  intro i j le
  unfold curve
  split_ifs <;> omega

/-- info: [(0, 8), (1, 7), (2, 4), (2, 4), (4, 2), (4, 2)] -/
#guard_msgs in
#eval outcomes (Batch.realize curve 6)

#guard separate.frontier == {(0,12), (1,9), (2,7), (3,5), (5,2)}
#guard shared.frontier == {(0,12), (1,7), (2,5), (3,2)}
#guard (Batch.realize curve 6).frontier == {(0,8), (1,7), (2,4), (4,2)}

/-- A choice between two guards has the same cardinality budgets as
one prescribed guard, but does not admit independent omission tests. -/
def eitherGuard (A : Finset Bool) (k : Nat) := 2 ≤ k ∧ (3 ≤ k ∨ A.Nonempty)

def prescribed (A : Finset Bool) (k : Nat) := 2 ≤ k ∧ (3 ≤ k ∨ true ∈ A)

theorem same_counts (b k : Nat) :
    (∃ A : Finset Bool, A.card ≤ b ∧ eitherGuard A k) ↔
    (∃ A : Finset Bool, A.card ≤ b ∧ prescribed A k) := by
  constructor
  · rintro ⟨A, le, floor, h | h⟩
    · exact ⟨A, le, floor, .inl h⟩
    · exact ⟨{true}, by rw [Finset.card_singleton]; exact h.card_pos.trans_le le,
        floor, .inr (Finset.mem_singleton_self _)⟩
  · rintro ⟨A, le, floor, h⟩
    exact ⟨A, le, floor, h.imp_right (fun mem => ⟨true, mem⟩)⟩

theorem prescribed_named : Batch.Named prescribed where
  up := by
    rintro A D j k ⟨lo, h | h⟩ sub le
    · exact ⟨lo.trans le, .inl (h.trans le)⟩
    · exact ⟨lo.trans le, .inr (sub h)⟩
  floor := fun h => h.1
  base := ⟨{true}, Finset.singleton_nonempty _, le_rfl, .inr (Finset.mem_singleton_self _)⟩
  free := ⟨3, by decide, .inl le_rfl⟩
  meet := by
    rintro A D k ⟨lo, h⟩ ⟨_, j⟩
    refine ⟨lo, or_iff_not_imp_left.mpr fun small => ?_⟩
    exact Finset.mem_inter.mpr ⟨h.resolve_left small, j.resolve_left small⟩

theorem alternative_obstruction : ¬ Batch.Named eitherGuard := by
  intro h
  have l : eitherGuard {true} 2 := ⟨le_rfl, .inr (Finset.singleton_nonempty _)⟩
  have r : eitherGuard {false} 2 := ⟨le_rfl, .inr (Finset.singleton_nonempty _)⟩
  obtain ⟨i, hi⟩ := (h.meet l r).2.resolve_left (by decide)
  simp at hi

end Foundation.Examples.ResearchGuardPareto
