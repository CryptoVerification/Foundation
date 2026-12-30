module

public import Foundation.Logic.Polygraph.Higher
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Factoring interacting comparisons through a finite family of observations

Vertices can themselves be proofs. An edge is a primitive comparison with
a named support and a local width. Runs are reversible tracks. Only the
allowed names and the maximum width are bounded, not the run length.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.Interaction

structure System (G X : Type) where
  Edge : X → X → Type
  needs : {x y : X} → Edge x y → Finset G
  width : {x y : X} → Edge x y → Nat

variable {G X Y : Type} {ι : Type} {V : ι → Type}
variable {A D : Finset G} {k l : Nat}

namespace System

variable (S : System G X)

abbrev Allowed (A : Finset G) (k : Nat) (x y : X) :=
  { e : S.Edge x y // S.needs e ⊆ A ∧ S.width e ≤ k }

abbrev Run (A : Finset G) (k : Nat) := Track (S.Allowed A k)

abbrev Reach (A : Finset G) (k : Nat) (x y : X) := Nonempty (S.Run A k x y)

variable {S} {x y : X}

def single (e : S.Edge x y) : S.Run (S.needs e) (S.width e) x y :=
  .step ⟨e, Finset.Subset.refl _, le_rfl⟩

def widen (sub : A ⊆ D) (le : k ≤ l) (p : S.Run A k x y) : S.Run D l x y :=
  p.map id (fun e => ⟨e.val, e.property.1.trans sub, e.property.2.trans le⟩)

/-- Substitute an entire track for each input edge, at its own budget. -/
def expand {T : System G Y} (f : X → Y)
    (onEdge : ∀ {u v} (e : S.Edge u v), T.Run (S.needs e) (S.width e) (f u) (f v)) :
    {u v : X} → S.Run A k u v → T.Run A k (f u) (f v)
  | _, _, .refl _ => .refl _
  | _, _, .step e => widen e.property.1 e.property.2 (onEdge e.val)
  | _, _, .comp p q => .comp (expand f onEdge p) (expand f onEdge q)
  | _, _, .inv p => .inv (expand f onEdge p)

/-- A budget-specific invariant refutes a proposed lift or fiber path. -/
theorem preserves {Z : Type} (f : X → Z)
    (h : ∀ {u v}, S.Allowed A k u v → f u = f v) (p : S.Run A k x y) : f x = f y := by
  induction p with
  | refl => rfl
  | step e => exact h e
  | comp _ _ l r => exact l.trans r
  | inv _ ih => exact ih.symm

end System

/-- A section provides a representative for every tuple. No injectivity
of the observation map is required. The list supplies a finite schedule. -/
structure View (X : Type) (V : ι → Type) where
  read : X → ∀ i, V i
  pack : (∀ i, V i) → X
  read_pack : ∀ z, read (pack z) = z
  order : List ι
  covers : ∀ i, i ∈ order

variable [DecidableEq ι]
variable (W : System G X) (L : ∀ i, System G (V i)) (v : View X V)

/-- Global edges, one-coordinate edges, and hidden fibers are the only
obligations. A lift may use other components temporarily. -/
structure Checks where
  project : ∀ {x y} (e : W.Edge x y) (i : ι),
    (L i).Run (W.needs e) (W.width e) (v.read x i) (v.read y i)
  lift : ∀ (i : ι) (z : ∀ j, V j) {a b} (e : (L i).Edge a b),
    W.Run ((L i).needs e) ((L i).width e)
      (v.pack (Function.update z i a)) (v.pack (Function.update z i b))
  fiber : ∀ x, W.Run ∅ 0 x (v.pack (v.read x))

def Exact : Prop :=
  ∀ (A : Finset G) (k : Nat) (x y : X),
    W.Reach A k x y ↔ ∀ i, (L i).Reach A k (v.read x i) (v.read y i)

variable {W L v} {x y : X}

namespace Checks
variable (c : Checks W L v)
include c

def split (p : W.Run A k x y) (i : ι) :
    (L i).Run A k (v.read x i) (v.read y i) :=
  System.expand (fun x => v.read x i) (fun e => c.project e i) p

def atIndex (i : ι) (z : ∀ j, V j) {a b : V i} (p : (L i).Run A k a b) :
    W.Run A k (v.pack (Function.update z i a)) (v.pack (Function.update z i b)) :=
  System.expand (fun t => v.pack (Function.update z i t)) (c.lift i z) p

end Checks

def partialTuple (s t : ∀ i, V i) (ids : List ι) (i : ι) :=
  if i ∈ ids then t i else s i

namespace Checks
variable (c : Checks W L v)
include c

/-- Install coordinates from the tail first. Duplicates in the schedule
are skipped. No assumption of commuting one-step transitions is used. -/
def assembleList {s t : ∀ i, V i} (p : ∀ i, (L i).Run A k (s i) (t i)) :
    (ids : List ι) → W.Run A k (v.pack s) (v.pack (partialTuple s t ids))
  | [] => Track.ofEq (congrArg v.pack (by funext i; simp [partialTuple]))
  | i :: ids => by
    let z := partialTuple s t ids
    have target : partialTuple s t (i :: ids) = Function.update z i (t i) := by
      funext j
      by_cases h : j = i
      · subst j; simp [partialTuple]
      · simp [partialTuple, z, h]
    refine Track.comp (b := v.pack (Function.update z i (t i))) ?_
      (Track.ofEq (congrArg v.pack target.symm))
    have previous := assembleList p ids
    by_cases done : i ∈ ids
    · have e : Function.update z i (t i) = z := by
        have eq : z i = t i := if_pos done
        rw [← eq, Function.update_eq_self]
      exact previous.comp (Track.ofEq (congrArg v.pack e.symm))
    · have e : Function.update z i (s i) = z := by
        have eq : z i = s i := if_neg done
        rw [← eq, Function.update_eq_self]
      have step := c.atIndex i z (p i)
      exact previous.comp (.comp (Track.ofEq (congrArg v.pack e.symm)) step)

def assemble (p : ∀ i, (L i).Run A k (v.read x i) (v.read y i)) :
    W.Run A k x y := by
  have body := c.assembleList p v.order
  have e : partialTuple (v.read x) (v.read y) v.order = v.read y := by
    funext i
    exact if_pos (v.covers i)
  exact .comp (System.widen (Finset.empty_subset _) (Nat.zero_le _) (c.fiber x))
    (.comp body (.comp (Track.ofEq (congrArg v.pack e))
      (.inv (System.widen (Finset.empty_subset _) (Nat.zero_le _) (c.fiber y)))))

theorem exactness : Exact W L v := by
  intro A k x y
  constructor
  · rintro ⟨p⟩ i
    exact ⟨c.split p i⟩
  · intro p
    exact ⟨c.assemble (fun i => Classical.choice (p i))⟩

end Checks

/-- Necessity uses exactness at each primitive's own budget and at
the empty budget. Existence of paths need not give an algorithm. -/
noncomputable def Exact.checks (h : Exact W L v) : Checks W L v where
  project e i := Classical.choice ((h _ _ _ _).mp ⟨System.single e⟩ i)
  lift i z a b e := by
    apply Classical.choice
    apply (h _ _ _ _).mpr
    intro j
    rw [v.read_pack, v.read_pack]
    by_cases eq : j = i
    · subst j; rw [Function.update_self, Function.update_self]; exact ⟨System.single e⟩
    · rw [Function.update_of_ne eq, Function.update_of_ne eq]
      exact ⟨.refl _⟩
  fiber x := by
    apply Classical.choice
    apply (h _ _ _ _).mpr
    intro i
    rw [v.read_pack]
    exact ⟨.refl _⟩

theorem exact_iff : Exact W L v ↔ Nonempty (Checks W L v) :=
  ⟨fun h => ⟨h.checks⟩, fun ⟨c⟩ => c.exactness⟩


namespace Checks

variable (c : Checks W L v)
include c

/-- Reassemble one split edge. This might take a detour, even on a
system where the existence of a comparison factors perfectly. -/
def replay (e : W.Allowed A k x y) : W.Run A k x y :=
  c.assemble (x := x) (y := y) (c.split (.step e))

/-- Retain the order of the original global edges. Only the projections
of a single edge are scheduled together. -/
def serial : {x y : X} → W.Run A k x y → W.Run A k x y
  | _, _, .refl x => .refl x
  | _, _, .step e => c.replay e
  | _, _, .comp p q => .comp (serial p) (serial q)
  | _, _, .inv p => .inv (serial p)

variable {H : {x y : X} → W.Run A k x y → W.Run A k x y → Type}

/-- For an explicitly specified higher presentation, one square per
allowed global edge suffices to relate a run to its serial expansion. -/
def serialCell (square : ∀ {x y} (e : W.Allowed A k x y),
    Four H (.step e) (c.replay e)) :
    {x y : X} → (p : W.Run A k x y) → Four H p (c.serial p)
  | _, _, .refl _ => .refl _
  | _, _, .step e => square e
  | _, _, .comp p q => .comp (serialCell square p) (serialCell square q)
  | _, _, .inv p => .inverse (serialCell square p)

theorem serial_iff :
    (∀ {x y} (p : W.Run A k x y), Nonempty (Four H p (c.serial p))) ↔
    (∀ {x y} (e : W.Allowed A k x y), Nonempty (Four H (.step e) (c.replay e))) := by
  constructor
  · intro h x y e
    exact h (.step e)
  · intro h x y p
    exact ⟨c.serialCell (fun e => Classical.choice (h e)) p⟩

end Checks
end Foundation.Logic.Polygraph.Interaction
