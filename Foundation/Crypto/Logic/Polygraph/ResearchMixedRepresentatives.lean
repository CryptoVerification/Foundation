module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedCompletion
public import Foundation.Crypto.Logic.Polygraph.ResearchCircuitEquality

/-!
# Ground congruence closure with typed mixed proof tracks

Identify subcircuits of a finite rule list by merging their current
representatives. Close under the one-layer constructor keys and build
a total bottom-up evaluator. Representatives may be cyclic as equations,
but evaluating an input never recurses into a replacement.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground

open Foundation.Logic.Polygraph
open Foundation.Logic.Polygraph.StructuralTransport

variable {Box Req Budget Rule : Type}
variable {s : Signature Box Req Budget} {ruleset : Rule → Relator s}
variable {a b : Port s}

abbrev Packed (sig : Signature Box Req Budget) := Σ i j : Port sig, Circuit sig i j
def pack (p : Circuit s a b) : Packed s := ⟨a, b, p⟩

theorem pack_inj {p q : Circuit s a b} (h : pack p = pack q) : p = q := by
  simpa only [pack, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h

inductive Link (original : Rule → Relator s) : Packed s → Packed s → Type where
  | intro {i j : Port s} {p q : Circuit s i j} (walk : Walk original p q) :
    Link original (pack p) (pack q)

def Link.refl (x : Packed s) : Link ruleset x x := .intro (.refl x.2.2)

def Link.inv {x y : Packed s} (l : Link ruleset x y) : Link ruleset y x := by
  cases l with
  | intro w => exact .intro (.inv w)

def Link.trans {x y z : Packed s} (l : Link ruleset x y) (k : Link ruleset y z) :
    Link ruleset x z := by
  cases l with
  | intro w =>
    cases k with
    | intro v => exact .intro (.comp w v)

structure Item (original : Rule → Relator s) (x : Packed s) where
  dest : Packed s
  route : Link original x dest

abbrev Table (original : Rule → Relator s) := ∀ x, Item original x

def typed (t : Table ruleset) (p : Circuit s a b) : Σ q, Walk ruleset p q := by
  obtain ⟨y, h⟩ := t (pack p)
  cases h with
  | intro w => exact ⟨_, w⟩

def value (t : Table ruleset) (p : Circuit s a b) := (typed t p).1

theorem value_pack (t : Table ruleset) (p : Circuit s a b) :
    pack (value t p) = (t (pack p)).dest := by
  unfold value typed
  generalize t (pack p) = u
  obtain ⟨y,h⟩ := u
  cases h
  rfl

def key (t : Table ruleset) : {i j : Port s} → Circuit s i j → Circuit s i j
  | _, _, .wire w => WirePass.output (.wire w)
  | _, _, .box l => .box l
  | _, _, .seq p q => .seq (value t p) (value t q)
  | _, _, .tensor p q => .tensor (value t p) (value t q)

def keyWalk (t : Table ruleset) : {i j : Port s} → (p : Circuit s i j) → Walk ruleset p (key t p)
  | _, _, .wire w => normalize w
  | _, _, .box _ => .refl _
  | _, _, .seq p q => .comp ((Placement.seqLeft q).track (typed t p).2)
      ((Placement.seqRight (value t p)).track (typed t q).2)
  | _, _, .tensor p q => .comp ((Placement.tensorLeft q).track (typed t p).2)
      ((Placement.tensorRight (value t p)).track (typed t q).2)

def tag (t : Table ruleset) (x : Packed s) := pack (key t x.2.2)

def byKey (t : Table ruleset) (x y : Packed s) (eq : tag t x = tag t y) : Link ruleset x y :=
  (show Link ruleset x (tag t y) from eq ▸ Link.intro (keyWalk t x.2.2)).trans
    (.inv (.intro (keyWalk t y.2.2)))

def sub : {i j : Port s} → Circuit s i j → List (Packed s)
  | _, _, .seq p q => pack (.seq p q) :: (sub p ++ sub q)
  | _, _, .tensor p q => pack (.tensor p q) :: (sub p ++ sub q)
  | _, _, .box l => [pack (.box l)]
  | _, _, .wire w => [pack (.wire w)]

theorem self_mem (p : Circuit s a b) : pack p ∈ sub p := by cases p <;> simp [sub]

def domain (original : Rule → Relator s) (ids : List Rule) : List (Packed s) :=
  ids.flatMap fun i => sub (original i).left ++ sub (original i).right

section
variable [DecidableEq (Packed s)]

def merge (t : Table ruleset) (x y : Packed s) (w : Link ruleset x y) : Table ruleset :=
  fun z => if eq : (t z).dest = (t x).dest then
    ⟨(t y).dest, (show Link ruleset z (t x).dest from eq ▸ (t z).route).trans
      ((t x).route.inv.trans (w.trans (t y).route))⟩
  else t z

def image (pool : List (Packed s)) (t : Table ruleset) : Finset (Packed s) :=
  pool.toFinset.image fun x => (t x).dest

theorem merge_smaller {pool : List (Packed s)} (t : Table ruleset) {x y : Packed s}
    (hx : x ∈ pool) (hy : y ∈ pool) (w : Link ruleset x y)
    (ne : (t x).dest ≠ (t y).dest) :
    (image pool (merge t x y w)).card < (image pool t).card := by
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_image.mpr
    unfold merge
    split
    · exact ⟨y,List.mem_toFinset.mpr hy,rfl⟩
    · exact ⟨z,hz,rfl⟩
  · intro h
    have he : (t x).dest ∈ image pool t := Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩
    obtain ⟨z,_,e⟩ := Finset.mem_image.mp (h he)
    unfold merge at e
    split at e
    · exact ne e.symm
    · exact (by assumption : (t z).dest ≠ (t x).dest) e

omit [DecidableEq (Packed s)] in
theorem in_domain {ids : List Rule} {i : Rule} (h : i ∈ ids) :
    sub (ruleset i).left ⊆ domain ruleset ids ∧ sub (ruleset i).right ⊆ domain ruleset ids :=
  ⟨fun _ u => List.mem_flatMap.mpr ⟨i,h,List.mem_append_left _ u⟩,
    fun _ u => List.mem_flatMap.mpr ⟨i,h,List.mem_append_right _ u⟩⟩

structure Closed (original : Rule → Relator s) (ids : List Rule) where
  table : Table original
  roots : ∀ i ∈ ids, (table (pack (original i).left)).dest = (table (pack (original i).right)).dest
  consistent : ∀ x ∈ domain original ids, ∀ y ∈ domain original ids,
    tag table x = tag table y → (table x).dest = (table y).dest

def saturate (ids : List Rule) (t : Table ruleset) : Closed ruleset ids := by
  let pool := domain ruleset ids
  let bad := fun i =>
    decide ((t (pack (ruleset i).left)).dest ≠ (t (pack (ruleset i).right)).dest)
  let clash := fun z : Packed s × Packed s =>
    decide (tag t z.1 = tag t z.2 ∧ (t z.1).dest ≠ (t z.2).dest)
  cases found : ids.find? bad with
  | some i =>
    have hh := List.find?_some found
    have ne := of_decide_eq_true hh
    have mem := in_domain (ruleset := ruleset) (List.mem_of_find?_eq_some found)
    have smaller := merge_smaller t (mem.1 (self_mem _)) (mem.2 (self_mem _))
      (.intro (.step (boxStep i))) ne
    exact saturate ids (merge t _ _ (.intro (.step (boxStep i))))
  | none =>
    cases pair : (pool.product pool).find? clash with
    | some z =>
      have hh := List.find?_some pair
      have both := of_decide_eq_true hh
      have mem := List.mem_product.mp (List.mem_of_find?_eq_some pair)
      have smaller := merge_smaller t mem.1 mem.2 (byKey t z.1 z.2 both.1) both.2
      exact saturate ids (merge t _ _ (byKey t z.1 z.2 both.1))
    | none =>
      refine ⟨t, ?_, ?_⟩
      · intro i hi
        by_contra ne
        exact List.find?_eq_none.mp found i hi (decide_eq_true ne)
      · intro x hx y hy eq
        by_contra ne
        exact List.find?_eq_none.mp pair (x,y) (List.mem_product.mpr ⟨hx,hy⟩)
          (decide_eq_true (show tag t x = tag t y ∧ (t x).dest ≠ (t y).dest from ⟨eq,ne⟩))
termination_by (image (domain ruleset ids) t).card
decreasing_by all_goals exact smaller

variable {ids : List Rule}

def lookup (closed : Closed ruleset ids) : Table ruleset := fun x =>
  let t := closed.table
  match found : (domain ruleset ids).find? (fun z => decide (x = tag t z)) with
  | none => ⟨x, .refl x⟩
  | some z =>
    have hh := List.find?_some found
    let eq : x = tag t z := of_decide_eq_true hh
    ⟨(t z).dest, (show Link ruleset x z from eq.symm ▸
      Link.inv (Link.intro (keyWalk t z.2.2))).trans (t z).route⟩

theorem lookup_key (closed : Closed ruleset ids) (x : Packed s) (mem : x ∈ domain ruleset ids) :
    (lookup closed (tag closed.table x)).dest = (closed.table x).dest := by
  unfold lookup
  dsimp only
  split
  next h =>
    exact False.elim (List.find?_eq_none.mp h x mem (decide_eq_true rfl))
  next z h =>
    have hh := List.find?_some h
    exact (closed.consistent x mem z (List.mem_of_find?_eq_some h)
      (of_decide_eq_true hh)).symm

theorem lookup_value (closed : Closed ruleset ids) (p : Circuit s a b)
    (mem : pack p ∈ domain ruleset ids) :
    value (lookup closed) (key closed.table p) = value closed.table p := by
  apply pack_inj
  rw [value_pack, value_pack]
  exact lookup_key closed (pack p) mem

def output (closed : Closed ruleset ids) : {i j : Port s} → Circuit s i j → Circuit s i j
  | _, _, .wire w => value (lookup closed) (WirePass.output (.wire w))
  | _, _, .box l => value (lookup closed) (.box l)
  | _, _, .seq p q => value (lookup closed) (.seq (output closed p) (output closed q))
  | _, _, .tensor p q => value (lookup closed) (.tensor (output closed p) (output closed q))

def path (closed : Closed ruleset ids) : {i j : Port s} → (p : Circuit s i j) →
    Walk ruleset p (output closed p)
  | _, _, .wire w => .comp (normalize w) (typed (lookup closed) (WirePass.output (.wire w))).2
  | _, _, .box l => (typed (lookup closed) (.box l)).2
  | _, _, .seq p q => .comp
    (.comp ((Placement.seqLeft q).track (path closed p))
      ((Placement.seqRight (output closed p)).track (path closed q)))
    (typed (lookup closed) (.seq (output closed p) (output closed q))).2
  | _, _, .tensor p q => .comp
    (.comp ((Placement.tensorLeft q).track (path closed p))
      ((Placement.tensorRight (output closed p)).track (path closed q)))
    (typed (lookup closed) (.tensor (output closed p) (output closed q))).2

theorem agrees (closed : Closed ruleset ids) (p : Circuit s a b)
    (mem : sub p ⊆ domain ruleset ids) : output closed p = value closed.table p := by
  have h := lookup_value closed p (mem (self_mem p))
  induction p with
  | wire | box => exact h
  | seq p q ih jh | tensor p q ih jh =>
    have left : sub p ⊆ domain ruleset ids :=
      fun _ u => mem (List.mem_cons_of_mem _ (List.mem_append_left _ u))
    have right : sub q ⊆ domain ruleset ids :=
      fun _ u => mem (List.mem_cons_of_mem _ (List.mem_append_right _ u))
    simp only [output, ih left (lookup_value closed p (left (self_mem p))),
      jh right (lookup_value closed q (right (self_mem q)))]
    exact h

def fromClosed (closed : Closed ruleset ids) (all : ∀ i, i ∈ ids) :
    Representatives ruleset where
  target := output closed
  path := path closed
  stable := by
    intro a b p q step
    induction step with
    | root r =>
      cases r with
      | rule i =>
        cases i with
        | inl i =>
          have mem := in_domain (ruleset := ruleset) (all i)
          change output closed (ruleset i).left = output closed (ruleset i).right
          rw [agrees closed _ mem.1, agrees closed _ mem.2]
          apply pack_inj
          rw [value_pack, value_pack]
          exact closed.roots i (all i)
        | inr r =>
          cases r with
          | wire w => exact congrArg (value (lookup closed)) (WirePass.wire_step_output w)
    | seqLeft _ _ ih | seqRight _ _ ih | tensorLeft _ _ ih | tensorRight _ _ ih =>
      simp only [output, ih]

/-- Every finite catalogue of ground rules. No orientation, termination
or shape condition on either side of an equation. -/
def build (original : Rule → Relator s) (ids : List Rule) (all : ∀ i, i ∈ ids) :
    Representatives original :=
  fromClosed (saturate ids (fun x => ⟨x, .refl x⟩)) all

def solve (n : Representatives ruleset) (p q : Circuit s a b) : Option (Walk ruleset p q) :=
  if same : pack (n.target p) = pack (n.target q) then
    some (.comp (n.path p) (.inv (via n _ _ (pack_inj same.symm))))
  else none

theorem solve_iff (n : Representatives ruleset) (p q : Circuit s a b) :
    (solve n p q).isSome = true ↔ Nonempty (Walk ruleset p q) := by
  unfold solve
  split
  · rename_i same
    exact iff_of_true rfl ⟨.comp (n.path p) (.inv (via n _ _ (pack_inj same.symm)))⟩
  · rename_i diff
    exact iff_of_false (by simp) (fun ⟨w⟩ => diff (congrArg pack (constantOn n w)))

end

variable [DecidableEq Box] [DecidableEq s.PortAtom]

def fromList (original : Rule → Relator s) (ids : List Rule) (all : ∀ i, i ∈ ids) :
    Representatives original :=
  letI := CircuitSyntax.decideBundle s
  build original ids all

def search (original : Rule → Relator s) (ids : List Rule) (all : ∀ i, i ∈ ids)
    (p q : Circuit s a b) : Option (Walk original p q) :=
  letI := CircuitSyntax.decideBundle s
  solve (fromList original ids all) p q

theorem search_iff (original : Rule → Relator s) (ids : List Rule) (all : ∀ i, i ∈ ids)
    (p q : Circuit s a b) :
    (search original ids all p q).isSome = true ↔ Nonempty (Walk original p q) :=
  letI := CircuitSyntax.decideBundle s
  solve_iff (fromList original ids all) p q

namespace Example

def sig : Signature Nat Bool Unit where
  PortAtom := Unit
  inputs _ := .atom ()
  outputs _ := .atom ()
  needs _ := ∅
  charges _ := {()}

abbrev port : Port sig := .atom ()
abbrev Endo := Circuit sig port port

def post (x : Endo) : Endo := .seq x (.wire (.identity port))

def catalogue : Fin 4 → Relator sig
  | 0 => ⟨port, port, .box 0, .box 1, {false}, rfl⟩
  | 1 => ⟨port, port, post (.box 0), .box 2, ∅, by simp [post, Circuit.charges, sig]⟩
  | 2 => ⟨port, port, post (.box 1), .box 3, ∅, by simp [post, Circuit.charges, sig]⟩
  | 3 => ⟨port, port, .box 4, post (.box 4), {true}, by simp [post, Circuit.charges, sig]⟩

def ids : List (Fin 4) := [0, 1, 2, 3]
theorem covered : ∀ i, i ∈ ids := by decide

def reps : Representatives catalogue :=
  letI : DecidableEq sig.PortAtom := inferInstanceAs (DecidableEq Unit)
  fromList catalogue ids covered

def run (p q : Endo) : Option (Walk catalogue p q) :=
  letI : DecidableEq sig.PortAtom := inferInstanceAs (DecidableEq Unit)
  letI := CircuitSyntax.decideBundle sig
  solve reps p q

/-- The old expansion strategy would need a finite image equal to itself
followed by one more wire. -/
def leftDepth : {i j : Port sig} → Circuit sig i j → Nat
  | _, _, .seq p _ => leftDepth p + 1
  | _, _, _ => 0

theorem noExpansion (e : Expansion catalogue) :
    ¬ ∀ i, e.output (catalogue i).left = e.output (catalogue i).right := by
  intro ok
  have bad : leftDepth (e.image 4) = leftDepth (e.image 4) + 1 :=
    congrArg leftDepth (ok 3)
  omega

end Example

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground
