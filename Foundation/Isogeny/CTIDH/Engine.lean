module

public import Foundation.Isogeny.CTIDH.Run
public import Foundation.Isogeny.CSIDH.Action

/-!
# CTIDH implemented by signed CSIDH steps

Each paid slot evaluates the requested signed prime step by the underlying
curve implementation. The algorithm has no oracle for evaluating the whole
class group action.
-/

@[expose] public section

namespace CTIDH
open Layout Schedule

variable {L : Layout} {G X A : Type} [CommGroup G] [MulAction G X] {d : ℕ}

/-- A partition using every prime index exactly once. -/
abbrev Partition (L : Layout) (d : ℕ) := (Σ i, Fin (L.width i)) ≃ Fin d

/-- Implementation of the signed steps and their batch placement. -/
structure Engine (L : Layout) (G X : Type) [CommGroup G] [MulAction G X] (d : ℕ) where
  /-- Local positive and negative steps. -/
  action : CSIDH.Action G X d
  /-- Map each batch position to a distinct prime index. -/
  index : Partition L d

namespace Engine

variable (E : Engine L G X d)

/-- Classes in the order determined by the partition. -/
def classes : L.Classes G := fun i j => E.action.prime (E.index ⟨i, j⟩)

/-- Signed step in a single slot, skipping inactive and unsuccessful batches. -/
def slot (s : L.State X) (pick : L.Picks) (f : Fin L.batches → Bool)
    (x : X) (i : Fin L.batches) : X :=
  let j := (pick i (s.rest i)).val
  if paid s.budget f i then E.action.move (E.index ⟨i, j⟩) (s.rest i j).sign x else x

theorem slot_eq (s : L.State X) (pick : L.Picks) (f : Fin L.batches → Bool)
    (x : X) (i : Fin L.batches) :
    E.slot s pick f x i = s.contribution pick f E.classes i • x := by
  simp only [slot, State.contribution]
  split
  · exact E.action.move_eq _ _ _
  · simp

theorem fold_eq (s : L.State X) (pick : L.Picks) (f : Fin L.batches → Bool)
    (x : X) (order : List (Fin L.batches)) :
    order.foldl (E.slot s pick f) x =
      (order.map (s.contribution pick f E.classes)).prod • x := by
  induction order generalizing x with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, E.slot_eq, ← mul_smul, mul_comm, List.map_cons, List.prod_cons]

/-- Sequential realization of the restricted atomic block. -/
def block (s : L.State X) (pick : L.Picks) (f : Fin L.batches → Bool)
    (order : List (Fin L.batches)) : L.State X :=
  ⟨spend s.budget f, s.remaining pick f, order.foldl (E.slot s pick f) s.point⟩

theorem block_eq (s : L.State X) (pick : L.Picks) (f : Fin L.batches → Bool)
    {order : List (Fin L.batches)} (h : order.Perm (List.finRange L.batches)) :
    E.block s pick f order = s.step pick f E.classes := by
  rw [block, E.fold_eq, (h.map (s.contribution pick f E.classes)).prod_eq,
    ← List.ofFn_eq_map, List.prod_ofFn]
  rfl

/-- Evaluate successive blocks and stop at completion. -/
def execute (pick : L.Picks) : L.State X → Tape L.batches → Option X
  | s, [] => if s.budget = 0 then some s.point else none
  | s, f :: fs =>
    if s.budget = 0 then some s.point
    else execute pick (E.block s pick f (List.finRange L.batches)) fs

theorem execute_eq (pick : L.Picks) (s : L.State X) (t : Tape L.batches) :
    E.execute pick s t = (run E.classes pick s t).2 := by
  induction t generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [execute, run]
    split
    · rfl
    · rw [ih, E.block_eq _ _ _ (List.Perm.refl _)]

theorem complete (p : L.Plan) (a : L.Secret) (x : X) :
    E.execute p.pick (start a x) p.tape = some (key E.classes a • x) := by
  rw [E.execute_eq, run_complete _ _ _ _ _ p.complete]

/-- Output of the sequential curve computation with a complete plan. -/
def walk (p : L.Plan) (a : L.Secret) (x : X) : X :=
  (E.execute p.pick (start a x) p.tape).get (by rw [E.complete p a x]; rfl)

theorem walk_eq (p : L.Plan) (a : L.Secret) (x : X) :
    E.walk p a x = key E.classes a • x := by
  simp [walk, E.complete p a x]

/-- Publish the resulting encoded curve. -/
def publish (C : CSIDH.Codec X A) (p : L.Plan) (a : L.Secret) : A :=
  C.encode (E.walk p a E.action.base)

/-- Reject malformed peer keys before running any signed steps. -/
def derive (C : CSIDH.Codec X A) (p : L.Plan) (a : L.Secret) (peer : A) : Option A :=
  (C.decode peer).map fun x => C.encode (E.walk p a x)

theorem reject (C : CSIDH.Codec X A) (p : L.Plan) (a : L.Secret) (peer : A)
    (h : C.decode peer = none) : E.derive C p a peer = none := by
  simp [derive, h]

theorem agreement (C : CSIDH.Codec X A) (pa pb qa qb : L.Plan) (a b : L.Secret) :
    ∃ z, E.derive C qa a (E.publish C pb b) = some z ∧
      E.derive C qb b (E.publish C pa a) = some z := by
  refine ⟨C.encode ((key E.classes a * key E.classes b) • E.action.base), ?_⟩
  simp only [derive, publish, C.complete, Option.map_some, walk_eq, ← mul_smul,
    mul_comm (key E.classes a), and_self]

end Engine
end CTIDH
