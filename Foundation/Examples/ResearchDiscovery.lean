module

public import Foundation.Logic.Polygraph.ResearchDiscoveryCost
meta import Foundation.Logic.Polygraph.ResearchDiscoveryCost

/-!
# Discovery tests and non-uniqueness of maximum-arity decompositions
-/

@[expose] public section

namespace Foundation.Examples.ResearchDiscovery
open Foundation.Logic.Polygraph
open Foundation.Logic.Polygraph.Interaction
open Foundation.Logic.Polygraph.Interaction.Discovery

/-- A finite table of generators, with distinct identities for parallel edges. -/
structure Row (n : Nat) where
  src : Fin n
  dst : Fin n
  names : Finset Unit
  width : Nat
  ticks : Nat

variable {m n : Nat} (t : Fin m → Row n)

inductive Edge : Fin n → Fin n → Type where
  | atRow (i : Fin m) : Edge (t i).src (t i).dst

def sys : System Unit (Fin n) where
  Edge := Edge t
  needs := fun {_ _} e => match e with | .atRow i => (t i).names
  width := fun {_ _} e => match e with | .atRow i => (t i).width

def inventory : Inventory (sys t) where
  arcs := (List.finRange m).map fun i => ⟨(t i).src, (t i).dst, Edge.atRow (t := t) i⟩
  covers := by
    intro x y e
    cases e with
    | atRow i => exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

def fee (a : Arc (sys t)) : Nat := by
  rcases a with ⟨x,y,e⟩
  cases e with
  | atRow i => exact (t i).ticks

def square : Fin 7 → Row 4 := fun i => ([
  ⟨0,1,∅,1,1⟩, ⟨2,3,∅,1,7⟩,
  ⟨0,2,∅,5,7⟩, ⟨1,3,∅,5,1⟩,
  ⟨0,2,{()},2,1⟩, ⟨1,3,{()},2,2⟩,
  ⟨0,3,∅,5,8⟩] : List (Row 4)).get i

def broken : Fin 1 → Row 4 := fun _ => ⟨0,1,∅,1,1⟩

/-- info: (16, 2) -/
#guard_msgs in
#eval ((inventory square).discover.length, (inventory square).maxArity)
/-- info: 0 -/
#guard_msgs in
#eval (inventory broken).discover.length
/-- info: [(0, 5, 2, 2), (1, 2, 2, 3), (0, 5, 1, 8)] -/
#guard_msgs in
#eval ((optimize (inventory square) 0 3 (fee square)).map
  (Plan.score (fee square))).eraseDups

def detected (E : Inventory (sys t)) : Option Nat :=
  match E.solve with
  | .found p _ _ _ => some p.arity
  | .impossible _ => none

/-- info: (some 2, none) -/
#guard_msgs in
#eval (detected square (inventory square), detected broken (inventory broken))

/-- Two parity classes. Movement within a class is free, crossing costs width one. -/
def parity : System Unit (Fin 6) where
  Edge _ _ := Unit
  needs _ := ∅
  width := fun {x y} _ => if x.val % 2 = y.val % 2 then 0 else 1

def allPairs : Inventory parity where
  arcs := (List.finRange 6).flatMap fun x =>
    (List.finRange 6).map fun y => ⟨x,y,()⟩
  covers := by
    intro x y e
    cases e
    exact List.mem_flatMap.mpr ⟨x, List.mem_finRange _,
      List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩

def dim (wide : Bool) (i : Fin 2) : Nat := if wide ∧ i = 1 then 3 else 2

def read (wide : Bool) (x : Fin 6) : Tuple (dim wide) := fun i =>
  ⟨if i = 0 then x.val % 2 else if wide then x.val / 2 else (x.val / 2) % 2, by
    unfold dim
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with h | h <;> subst i <;> cases wide <;> simp <;> omega⟩

def layout (wide : Bool) : Layout 6 := ⟨2, dim wide, read wide⟩

theorem onto (wide : Bool) : ∀ z : Tuple (dim wide), ∃ x, read wide x = z := by
  cases wide <;> decide

theorem accepted (wide : Bool) : allPairs.Accepts (layout wide) := by
  refine ⟨⟨le_rfl, fun i => ?_⟩, ?_⟩
  · change 2 ≤ dim wide i
    unfold dim
    split <;> decide
  change allPairs.Valid (read wide)
  refine ⟨onto wide, ?_, ?_⟩
  · intro x y eq
    have h : x.val % 2 = y.val % 2 := congrArg Fin.val (congrFun eq 0)
    refine ⟨.step ⟨(), Finset.empty_subset _, ?_⟩⟩
    change (if x.val % 2 = y.val % 2 then 0 else 1) ≤ 0
    simp [h]
  · intro a _ i u v sl
    refine ⟨.step ⟨(), Finset.empty_subset _, ?_⟩⟩
    change (if u.val % 2 = v.val % 2 then 0 else 1) ≤
      (if a.src.val % 2 = a.dst.val % 2 then 0 else 1)
    by_cases hi : i = 0
    · subst i
      have l : u.val % 2 = a.src.val % 2 := congrArg Fin.val sl.1
      have r : v.val % 2 = a.dst.val % 2 := congrArg Fin.val sl.2.1
      rw [l, r]
    · have h : u.val % 2 = v.val % 2 := congrArg Fin.val (sl.2.2 0 (Ne.symm hi))
      simp [h]

theorem maximum (wide : Bool) : layout wide ∈ allPairs.finest := by
  refine (allPairs.finest_iff _).mpr ⟨accepted wide, ?_⟩
  intro q h
  have bound := (bounds q h.1 h.2.1).1
  change q.arity ≤ 2
  by_contra! big
  have bad : (2:Nat)^3 ≤ 2^q.arity := Nat.pow_le_pow_right (by decide) big
  omega

theorem nonunique :
    layout false ∈ allPairs.finest ∧ layout true ∈ allPairs.finest ∧
    ¬ Nonempty (Tuple (dim false) ≃ Tuple (dim true)) := by
  refine ⟨maximum false, maximum true, ?_⟩
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  exact (show Fintype.card (Tuple (dim false)) ≠ Fintype.card (Tuple (dim true)) by decide) h

end Foundation.Examples.ResearchDiscovery
