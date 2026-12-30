module

public import Foundation.Logic.Polygraph.ResearchInteraction
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Max

/-!
# Discovery of finite budget-preserving product decompositions

The input lists every global edge. No local systems, observation maps,
sections, lifts or paths are supplied. Graphs are reversible.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.Interaction.Discovery

variable {G X : Type} {n r : Nat}

/-- Constructive choice from a finite list, with a certificate of membership. -/
def pick {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p]
    (ok : ∃ a ∈ xs, p a) : {a // a ∈ xs ∧ p a} := by
  match h : xs.find? (fun a => decide (p a)) with
  | none =>
    exfalso
    obtain ⟨a, mem, good⟩ := ok
    have hit : (xs.find? fun a => decide (p a)).isSome :=
      List.find?_isSome.mpr ⟨a, mem, by simp [good]⟩
    simp [h] at hit
  | some a => exact ⟨a, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

structure Arc (W : System G X) where
  src : X
  dst : X
  edge : W.Edge src dst

structure Inventory (W : System G X) where
  arcs : List (Arc W)
  covers : ∀ {x y} (e : W.Edge x y), (⟨x,y,e⟩ : Arc W) ∈ arcs

variable {W : System G X} {A : Finset G} {k : Nat} {x y : X}

/-- A growing set of reached vertices, with an actual path to each. -/
structure Tree (W : System G X) (A : Finset G) (k : Nat) (x : X) where
  seen : Finset X
  root : x ∈ seen
  path : ∀ y ∈ seen, W.Run A k x y

namespace Tree

variable [DecidableEq X] [DecidableEq G] (t : Tree W A k x)

def crosses (a : Arc W) : Prop :=
  W.needs a.edge ⊆ A ∧ W.width a.edge ≤ k ∧
    ((a.src ∈ t.seen ∧ a.dst ∉ t.seen) ∨ (a.dst ∈ t.seen ∧ a.src ∉ t.seen))

instance (a : Arc W) : Decidable (t.crosses a) := by unfold crosses; infer_instance

def add (h : y ∉ t.seen) (p : W.Run A k x y) :
    {u : Tree W A k x // u.seen.card = t.seen.card + 1} :=
  ⟨⟨insert y t.seen, Finset.mem_insert_of_mem t.root, fun z hz =>
    if e : z = y then e.symm ▸ p else t.path z ((Finset.mem_insert.mp hz).resolve_left e)⟩,
    Finset.card_insert_of_notMem h⟩

def grow (a : Arc W) (h : t.crosses a) :
    {u : Tree W A k x // u.seen.card = t.seen.card + 1} := by
  let edge : W.Run A k a.src a.dst := .step ⟨a.edge, h.1, h.2.1⟩
  by_cases mem : a.src ∈ t.seen
  · have dir := h.2.2.resolve_right (fun w => w.2 mem)
    exact t.add dir.2 ((t.path _ mem).comp edge)
  · have dir := h.2.2.resolve_left (fun w => mem w.1)
    exact t.add mem ((t.path _ dir.1).comp edge.inv)

variable (E : Inventory W)

omit [DecidableEq G] in
theorem closed (stop : ¬ ∃ a ∈ E.arcs, t.crosses a) (p : W.Run A k x y) :
    y ∈ t.seen := by
  have same : (x ∈ t.seen) = (y ∈ t.seen) := by
    apply System.preserves (fun z => z ∈ t.seen) _ p
    intro u v e
    apply propext
    constructor
    · intro hu
      by_contra hv
      exact stop ⟨_, E.covers e.val, e.property.1, e.property.2, .inl ⟨hu,hv⟩⟩
    · intro hv
      by_contra hu
      exact stop ⟨_, E.covers e.val, e.property.1, e.property.2, .inr ⟨hv,hu⟩⟩
  exact same.mp t.root

variable [Fintype X]

def close : (fuel : Nat) → (u : Tree W A k x) →
    Fintype.card X < u.seen.card + fuel →
    {v : Tree W A k x // ∀ z, W.Reach A k x z → z ∈ v.seen}
  | 0, u, h => False.elim (by have := Finset.card_le_univ u.seen; omega)
  | fuel+1, u, h =>
    if more : ∃ a ∈ E.arcs, u.crosses a then
      let a := pick E.arcs u.crosses more
      let v := u.grow a.val a.property.2
      close fuel v.val (by have := v.property; omega)
    else ⟨u, fun _ reach => reach.elim (u.closed E more)⟩

end Tree

namespace Inventory
variable [DecidableEq G] [DecidableEq X] [Fintype X] (E : Inventory W)

def paths (A : Finset G) (k : Nat) (x : X) :=
  Tree.close (W := W) (A := A) (k := k) (x := x) E (Fintype.card X)
    ⟨{x}, Finset.mem_singleton_self _, fun y h => Track.ofEq (Finset.mem_singleton.mp h).symm⟩
    (by simp)

def reachDec (A : Finset G) (k : Nat) (x y : X) : Decidable (W.Reach A k x y) :=
  let t := E.paths A k x
  if mem : y ∈ t.val.seen then .isTrue ⟨t.val.path y mem⟩
  else .isFalse (fun h => mem (t.property y h))

/-- Do not expand an identity or a direct move into a spanning-tree detour.
The first affordable direct edge wins ties, including its reverse. -/
def route (h : W.Reach A k x y) : W.Run A k x y := by
  by_cases same : x = y
  · exact Track.ofEq same
  let ok := fun a : Arc W => W.needs a.edge ⊆ A ∧ W.width a.edge ≤ k ∧
    ((a.src = x ∧ a.dst = y) ∨ (a.src = y ∧ a.dst = x))
  letI : DecidablePred ok := fun a => by unfold ok; infer_instance
  by_cases direct : ∃ a ∈ E.arcs, ok a
  · let a := pick E.arcs ok direct
    have fits := a.property.2
    let p : W.Run A k a.val.src a.val.dst := .step ⟨a.val.edge, fits.1, fits.2.1⟩
    by_cases fwd : a.val.src = x ∧ a.val.dst = y
    · exact .comp (Track.ofEq fwd.1.symm) (.comp p (Track.ofEq fwd.2))
    · have rev := fits.2.2.resolve_left fwd
      exact .comp (Track.ofEq rev.2.symm) (.comp p.inv (Track.ofEq rev.1))
  · exact (E.paths A k x).val.path y ((E.paths A k x).property y h)

end Inventory

abbrev Tuple (d : Fin r → Nat) := ∀ i, Fin (d i)

variable {d : Fin r → Nat}

inductive Projected (W : System G X) (f : X → Tuple d) (i : Fin r) :
    Fin (d i) → Fin (d i) → Type where
  | ofEdge {x y : X} (e : W.Edge x y) : Projected W f i (f x i) (f y i)

def components (W : System G X) (f : X → Tuple d) (i : Fin r) : System G (Fin (d i)) where
  Edge := Projected W f i
  needs := fun {_ _} e => match e with | .ofEdge g => W.needs g
  width := fun {_ _} e => match e with | .ofEdge g => W.width g

/-- Endpoints agree off the changing coordinate. -/
def Slice (f : X → Tuple d) (a : Arc W) (i : Fin r) (u v : X) : Prop :=
  f u i = f a.src i ∧ f v i = f a.dst i ∧ ∀ j, j ≠ i → f u j = f v j

instance (f : X → Tuple d) (a : Arc W) (i : Fin r) (u v : X) :
    Decidable (Slice f a i u v) := by unfold Slice; infer_instance

namespace Inventory
variable (E : Inventory W) (f : X → Tuple d)

def Valid : Prop :=
  (∀ z, ∃ x, f x = z) ∧
  (∀ x y, f x = f y → W.Reach ∅ 0 x y) ∧
  ∀ a ∈ E.arcs, ∀ i u v, Slice f a i u v →
    W.Reach (W.needs a.edge) (W.width a.edge) u v

variable [DecidableEq G] [DecidableEq X] [Fintype X]
instance : Decidable (E.Valid f) := by
  letI : ∀ A k x y, Decidable (W.Reach A k x y) := E.reachDec
  unfold Valid
  infer_instance

end Inventory

/-- Each projected edge is charged its original budget. If *any*
family of local systems works for this readout, these tests succeed. -/
theorem valid_of_exact (E : Inventory W)
    {L : ∀ i : Fin r, System G (Fin (d i))} {v : View X (fun i => Fin (d i))}
    (h : Exact W L v) : E.Valid v.read := by
  refine ⟨fun z => ⟨v.pack z, v.read_pack z⟩, ?_, ?_⟩
  · intro x y eq
    exact (h _ _ _ _).mpr fun i => ⟨Track.ofEq (congrFun eq i)⟩
  · intro a _ i u w slice
    obtain ⟨left, right, same⟩ := slice
    apply (h _ _ _ _).mpr
    intro j
    by_cases eq : j = i
    · subst j
      rw [left, right]
      exact (h _ _ _ _).mp ⟨System.single a.edge⟩ i
    · exact ⟨Track.ofEq (same j eq)⟩

variable {S : System G (Fin n)}

namespace Inventory
variable (E : Inventory S) (f : Fin n → Tuple d)

def view (h : E.Valid f) : View (Fin n) (fun i => Fin (d i)) where
  read := f
  pack z := (pick (List.finRange n) (fun x => f x = z)
    (by simpa using h.1 z)).val
  read_pack z := (pick (List.finRange n) (fun x => f x = z)
    (by simpa using h.1 z)).property.2
  order := List.finRange r
  covers := by simp

variable [DecidableEq G]

def checks (h : E.Valid f) : Checks S (components S f) (E.view f h) where
  project e i := .step ⟨.ofEdge e, Finset.Subset.refl _, le_rfl⟩
  lift i z a b e := by
    cases e with
    | ofEdge g =>
      apply E.route
      apply h.2.2 _ (E.covers g) i
      unfold Slice
      have sec : ∀ t, f ((E.view f h).pack t) = t := (E.view f h).read_pack
      rw [sec, sec, Function.update_self, Function.update_self]
      refine ⟨rfl, rfl, ?_⟩
      intro j ne
      rw [Function.update_of_ne ne, Function.update_of_ne ne]
  fiber x := E.route (h.2.1 _ _ ((E.view f h).read_pack (f x)).symm)

theorem valid_iff :
    E.Valid f ↔ ∃ (L : ∀ i : Fin r, System G (Fin (d i)))
      (v : View (Fin n) (fun i => Fin (d i))), v.read = f ∧ Exact S L v := by
  constructor
  · intro h
    exact ⟨_, _, rfl, (E.checks f h).exactness⟩
  · rintro ⟨L, v, rfl, h⟩
    exact valid_of_exact E h

end Inventory


/-- Enumerate all dependent lookup tables on a finite domain. -/
def tables {B : Fin n → Type} (choices : ∀ i, List (B i)) : List (∀ i, B i) :=
  (List.pi (List.finRange n) choices).map fun f i => f i (List.mem_finRange _)

theorem tables_complete {B : Fin n → Type} (choices : ∀ i, List (B i))
    (f : ∀ i, B i) (mem : ∀ i, f i ∈ choices i) : f ∈ tables choices :=
  List.mem_map.mpr ⟨fun i _ => f i, (List.mem_pi _ _).mpr (fun i _ => mem i), rfl⟩

def tuples (d : Fin r → Nat) := tables (fun i => List.finRange (d i))

theorem mem_tuples (z : Tuple d) : z ∈ tuples d :=
  tables_complete _ z (fun _ => List.mem_finRange _)

structure Layout (n : Nat) where
  arity : Nat
  dims : Fin arity → Nat
  read : Fin n → Tuple dims

def Layout.Proper (p : Layout n) : Prop := 2 ≤ p.arity ∧ ∀ i, 2 ≤ p.dims i

instance (p : Layout n) : Decidable p.Proper := by unfold Layout.Proper; infer_instance

theorem bounds (p : Layout n) (h : p.Proper) (onto : Function.Surjective p.read) :
    2^p.arity ≤ n ∧ (∀ i, p.dims i ≤ n) ∧ (∏ i, p.dims i) ≤ n := by
  have bound : Fintype.card (Tuple p.dims) ≤ n := by
    simpa using Fintype.card_le_of_surjective p.read onto
  let embed : (Fin p.arity → Fin 2) → Tuple p.dims :=
    fun f i => ⟨(f i).val, lt_of_lt_of_le (f i).isLt (h.2 i)⟩
  have inj : Function.Injective embed := by
    intro f g eq
    exact funext fun i => Fin.ext (congrArg (fun j : Fin (p.dims i) => j.val) (congrFun eq i))
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fintype.card_pi_const] using (Fintype.card_le_of_injective embed inj).trans bound
  · intro i
    let z : Tuple p.dims := fun j => ⟨0, lt_of_lt_of_le (by decide) (h.2 j)⟩
    have hi : Function.Injective (fun a : Fin (p.dims i) => Function.update z i a) := by
      intro a b eq
      simpa using congrFun eq i
    simpa using (Fintype.card_le_of_injective _ hi).trans bound
  · simpa [Tuple, Fintype.card_pi] using bound

def candidates (n : Nat) : List (Layout n) :=
  ((List.range (n+1)).filter fun r => decide (2 ≤ r ∧ 2^r ≤ n)).flatMap fun r =>
    ((tables (B := fun _ : Fin r => Nat) (fun _ => List.range (n+1))).filter
      fun d => decide ((∀ i, 2 ≤ d i) ∧ (∏ i, d i) ≤ n)).flatMap fun d =>
        (tables (B := fun _ : Fin n => Tuple d) (fun _ => tuples d)).map (Layout.mk r d)

theorem candidate_complete (p : Layout n) (proper : p.Proper)
    (onto : Function.Surjective p.read) : p ∈ candidates n := by
  obtain ⟨pow, each, total⟩ := bounds p proper onto
  have small := Nat.lt_two_pow_self (n := p.arity)
  refine List.mem_flatMap.mpr ⟨p.arity, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    decide_eq_true ⟨proper.1, pow⟩⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨p.dims, List.mem_filter.mpr ⟨tables_complete _ _ ?_,
    decide_eq_true ⟨proper.2, total⟩⟩, ?_⟩
  · intro i; exact List.mem_range.mpr (Nat.lt_succ_of_le (each i))
  · exact List.mem_map.mpr ⟨p.read, tables_complete _ _ (fun i => mem_tuples _), rfl⟩

namespace Inventory
variable [DecidableEq G] (E : Inventory S)

def Accepts (p : Layout n) := p.Proper ∧ E.Valid p.read
instance (p : Layout n) : Decidable (E.Accepts p) := by unfold Accepts; infer_instance

def discover : List (Layout n) := (candidates n).filter fun p => decide (E.Accepts p)

theorem discover_iff (p : Layout n) : p ∈ E.discover ↔ E.Accepts p := by
  rw [discover, List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨candidate_complete _ h.1 h.2.1, h⟩⟩

theorem complete (p : Layout n) :
    p ∈ E.discover ↔ p.Proper ∧ ∃ (L : ∀ i, System G (Fin (p.dims i)))
      (v : View (Fin n) (fun i => Fin (p.dims i))), v.read = p.read ∧ Exact S L v :=
  (E.discover_iff p).trans (and_congr_right fun _ => E.valid_iff p.read)

def certify (p : Layout n) (h : p ∈ E.discover) :=
  E.checks p.read ((E.discover_iff p).mp h).2

def maxArity := (E.discover.map Layout.arity).foldr max 0

theorem greatest (p : Layout n) (h : E.Accepts p) : p.arity ≤ E.maxArity := by
  have m : p.arity ∈ E.discover.map Layout.arity := List.mem_map.mpr ⟨p, (E.discover_iff p).mpr h, rfl⟩
  unfold maxArity
  generalize E.discover.map Layout.arity = xs at *
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp m with eq | mem
    · rw [eq]; exact le_max_left _ _
    · exact le_trans (ih mem) (le_max_right _ _)


def finest := E.discover.filter fun p => decide (p.arity = E.maxArity)

theorem finest_iff (p : Layout n) :
    p ∈ E.finest ↔ E.Accepts p ∧ ∀ q, E.Accepts q → q.arity ≤ p.arity := by
  rw [finest, List.mem_filter, decide_eq_true_iff, discover_iff]
  constructor
  · rintro ⟨hp, eq⟩
    refine ⟨hp, ?_⟩
    intro q hq
    rw [eq]
    exact E.greatest q hq
  · rintro ⟨hp, h⟩
    refine ⟨hp, (E.greatest p hp).antisymm ?_⟩
    have all : ∀ j ∈ E.discover.map Layout.arity, j ≤ p.arity := by
      intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      exact h q ((E.discover_iff _).mp hq)
    unfold maxArity
    generalize E.discover.map Layout.arity = xs at *
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      exact max_le (all a List.mem_cons_self) (ih (fun j hj => all j (List.mem_cons_of_mem _ hj)))

theorem finest_exists (p : Layout n) (hp : E.Accepts p) : ∃ q, q ∈ E.finest := by
  let sizes := (E.discover.map Layout.arity).toFinset
  have m : p.arity ∈ sizes := List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨p, (E.discover_iff _).mpr hp, rfl⟩)
  have mem := sizes.max'_mem ⟨_, m⟩
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  refine ⟨q, (E.finest_iff _).mpr ⟨(E.discover_iff _).mp hq, ?_⟩⟩
  intro u hu
  rw [eq]
  exact sizes.le_max' _ (List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨u, (E.discover_iff _).mpr hu, rfl⟩))

theorem impossible_iff : E.discover = [] ↔ ¬ ∃ p, E.Accepts p := by
  simp only [List.eq_nil_iff_forall_not_mem, discover_iff, not_exists]


/-- Produce an executable witness of greatest arity, or a proof that no
proper readout works, even allowing arbitrary local systems. -/
inductive Result (E : Inventory S) where
  | found (p : Layout n) (accepted : E.Accepts p)
      (greatest : ∀ q, E.Accepts q → q.arity ≤ p.arity)
      (checks : Checks S (components S p.read) (E.view p.read accepted.2))
  | impossible (none : ¬ ∃ p, E.Accepts p)

def solve : Result E := by
  match h : E.finest with
  | [] =>
    apply Result.impossible
    rintro ⟨p, ok⟩
    obtain ⟨q, mem⟩ := E.finest_exists p ok
    rw [h] at mem
    cases mem
  | p :: _ =>
    have best := (E.finest_iff p).mp (by rw [h]; exact List.mem_cons_self)
    exact .found p best.1 best.2 (E.checks _ best.1.2)

/-- Completeness does not require the input factor types to have been
numbered in advance. Reindex any given finite family by finite ordinals. -/
theorem includes_finite {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, Fintype (V i)]
    {L : ∀ i, System G (V i)} {v : View (Fin n) V}
    (arity : 2 ≤ Fintype.card ι) (nontrivial : ∀ i, 2 ≤ Fintype.card (V i))
    (exactness : Exact S L v) :
    ∃ p ∈ E.discover, p.arity = Fintype.card ι ∧
      ∀ x y, p.read x = p.read y ↔ v.read x = v.read y := by
  let idx := (Fintype.equivFin ι).symm
  let sizes := fun i => Fintype.card (V (idx i))
  let code := fun i => Fintype.equivFin (V (idx i))
  let f : Fin n → Tuple sizes := fun x i => code i (v.read x (idx i))
  have same (x y : Fin n) : f x = f y ↔ v.read x = v.read y := by
    constructor
    · intro h
      funext j
      obtain ⟨i, rfl⟩ := idx.surjective j
      exact (code i).injective (congrFun h i)
    · intro h
      funext i
      exact congrArg (code i) (congrFun h (idx i))
  refine ⟨⟨_, sizes, f⟩, (E.discover_iff _).mpr ⟨⟨arity, fun i => nontrivial _⟩, ?_⟩, rfl, same⟩
  change E.Valid f
  constructor
  · intro z
    have pre (j : ι) : ∃ a : V j, ∀ i, ∀ h : idx i = j, (h ▸ (code i).symm (z i)) = a := by
      obtain ⟨i, rfl⟩ := idx.surjective j
      refine ⟨(code i).symm (z i), ?_⟩
      intro t h
      cases idx.injective h
      rfl
    choose a ha using pre
    refine ⟨v.pack a, ?_⟩
    funext i
    change code i (v.read (v.pack a) (idx i)) = z i
    rw [v.read_pack, ← ha _ i rfl]
    exact (code i).apply_symm_apply _
  refine ⟨?_, ?_⟩
  · intro x y e
    exact (exactness _ _ _ _).mpr fun j => ⟨Track.ofEq (congrFun ((same x y).mp e) j)⟩
  intro a _ i u w slice
  apply (exactness _ _ _ _).mpr
  intro j
  obtain ⟨t,rfl⟩ := idx.surjective j
  by_cases eq : t = i
  · subst t
    have l := (code i).injective slice.1
    have r := (code i).injective slice.2.1
    rw [l, r]
    exact (exactness _ _ _ _).mp ⟨System.single a.edge⟩ _
  · exact ⟨Track.ofEq ((code t).injective (slice.2.2 t eq))⟩

end Inventory
end Foundation.Logic.Polygraph.Interaction.Discovery
