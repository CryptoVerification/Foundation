module

public import Foundation.Crypto.Logic.Polygraph.GameProofHigher
public import Foundation.Crypto.Logic.Polygraph.GameProofEncoding

/-!
# Structural comparisons of directed game paths

Normalize the original typed syntax, including cyclic layouts and repeated
atoms. The empty relator type rules out every nonstructural comparison.
The decision procedure does not compare probability kernels or test
equality of realizers, hypotheses, or charges.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.ResearchGameNormalizer

open scoped ENNReal

variable {V A R B : Type} {L : Layout V A R B} {a b c : V}

def noRules (layout : Layout V A R B) : Empty → Relator layout := Empty.elim

abbrev Structural (p q : Plan L a b) := Cell L (noRules L) p q

/-- Accumulate the suffix on the right without repeatedly appending lists. -/
def push : {x y z : V} → Plan L x y → Plan L y z → Plan L x z
  | _, _, _, .identity _, tail => tail
  | _, _, _, .atom label, tail => .seq (.atom label) tail
  | _, _, _, .seq p q, tail => push p (push q tail)

def normal (p : Plan L a b) := push p (.identity b)

def pushCell : {x y z : V} → (p : Plan L x y) → (tail : Plan L y z) →
    Structural (.seq p tail) (push p tail)
  | _, _, _, .identity _, tail => .leftUnit tail
  | _, _, _, .atom label, tail => .refl (.seq (.atom label) tail)
  | _, _, _, .seq p q, tail =>
    .trans (.assoc p q tail) (.trans (.seq (.refl p) (pushCell q tail)) (pushCell p (push q tail)))

def normalize (p : Plan L a b) : Structural p (normal p) :=
  .trans (.symm (.rightUnit p)) (pushCell p (.identity b))

/-- The accumulator is invariant under every structural proof, even in a suffix context. -/
theorem push_eq {p q : Plan L a b} (h : Structural p q) (tail : Plan L b c) :
    push p tail = push q tail := by
  induction h generalizing c with
  | rule i => exact i.elim
  | refl => rfl
  | symm _ ih => exact (ih tail).symm
  | trans _ _ ih jh => exact (ih tail).trans (jh tail)
  | seq _ _ ih jh => simp only [push, jh tail, ih]
  | assoc => rfl
  | leftUnit => rfl
  | rightUnit => rfl

theorem normal_eq {p q : Plan L a b} (h : Structural p q) : normal p = normal q :=
  push_eq h (.identity b)

theorem idempotent (p : Plan L a b) : normal (normal p) = normal p :=
  (normal_eq (normalize p)).symm

def compareNormal (p q : Plan L a b) (same : normal p = normal q) : Structural p q :=
  .trans (normalize p) (.symm (same.symm ▸ normalize q))

theorem complete (p q : Plan L a b) :
    Nonempty (Structural p q) ↔ normal p = normal q :=
  ⟨fun ⟨cell⟩ => normal_eq cell, fun same => ⟨compareNormal p q same⟩⟩

/-- Erase parentheses and identities but retain order and multiplicity. -/
def word : {x y : V} → Plan L x y → List A → List A
  | _, _, .identity _, tail => tail
  | _, _, .atom label, tail => label :: tail
  | _, _, .seq p q, tail => word p (word q tail)

theorem word_eq {p q : Plan L a b} (h : Structural p q) (tail : List A) :
    word p tail = word q tail := by
  induction h generalizing tail with
  | rule i => exact i.elim
  | refl => rfl
  | symm _ ih => exact (ih tail).symm
  | trans _ _ ih jh => exact (ih tail).trans (jh tail)
  | seq _ _ ih jh => simp only [word, jh tail, ih]
  | assoc => rfl
  | leftUnit => rfl
  | rightUnit => rfl

def render (endVertex : V) : List A → PlanShape V A
  | [] => .identity endVertex
  | label :: tail => .seq (.atom label) (render endVertex tail)

theorem push_shape (p : Plan L a b) (tail : Plan L b c) (xs : List A)
    (ok : tail.shape = render c xs) : (push p tail).shape = render c (word p xs) := by
  induction p generalizing xs with
  | identity => exact ok
  | atom => simp only [push, Plan.shape, ok, word, render]
  | seq _ q ih jh => exact ih _ _ (jh tail xs ok)

theorem normal_of_word (p q : Plan L a b) (same : word p [] = word q []) :
    normal p = normal q := by
  classical
  apply Plan.shape_injective
  exact (push_shape p (.identity b) [] rfl).trans
    ((congrArg (render b) same).trans (push_shape q (.identity b) [] rfl).symm)

/-- Only equality of labels is needed by the algorithm. -/
def solve [DecidableEq A] (p q : Plan L a b) : Option (Structural p q) :=
  if same : word p [] = word q [] then some (compareNormal p q (normal_of_word p q same))
  else none

theorem solve_iff [DecidableEq A] (p q : Plan L a b) :
    (solve p q).isSome = true ↔ Nonempty (Structural p q) := by
  unfold solve
  split
  · rename_i same
    exact iff_of_true rfl ((complete p q).mpr (normal_of_word p q same))
  · rename_i diff
    exact iff_of_false (by simp) (fun ⟨cell⟩ => diff (word_eq cell []))

/-- Count only associativity and unit rewrites in a structural derivation. -/
def moves : {x y : V} → {p q : Plan L x y} → Structural p q → Nat
  | _, _, _, _, .rule i => i.elim
  | _, _, _, _, .refl _ => 0
  | _, _, _, _, .symm h => moves h
  | _, _, _, _, .trans h k | _, _, _, _, .seq h k => moves h + moves k
  | _, _, _, _, .assoc .. | _, _, _, _, .leftUnit _ | _, _, _, _, .rightUnit _ => 1

def overhead : {x y : V} → Plan L x y → Nat
  | _, _, .identity _ => 1
  | _, _, .atom _ => 0
  | _, _, .seq p q => 1 + overhead p + overhead q

theorem push_moves (p : Plan L a b) (tail : Plan L b c) :
    moves (pushCell p tail) = overhead p := by
  induction p generalizing c with
  | identity => rfl
  | atom => rfl
  | seq p q ih jh =>
    simp only [pushCell, moves, overhead]
    erw [ih (push q tail), jh tail]
    omega

theorem compare_moves (p q : Plan L a b) (same : normal p = normal q) :
    moves (compareNormal p q same) = 2 + overhead p + overhead q := by
  have castMoves {x y z : Plan L a b} (eq : y = z) (h : Structural x y) :
      moves (show Structural x z from eq ▸ h) = moves h := by
    subst z
    rfl
  simp only [compareNormal, moves, castMoves, normalize]
  erw [push_moves p, push_moves q]
  omega

variable [DecidableEq R]

/-- No additional interior assumptions appear, including under symmetry. -/
theorem needs_exact {p q : Plan L a b} (h : Structural p q) :
    h.needs L (noRules L) = p.needs L ∧ p.needs L = q.needs L := by
  induction h with
  | rule i => exact i.elim
  | refl => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.trans ih.2, ih.2.symm⟩
  | trans _ _ ih jh =>
    simp only [Cell.needs, ih.1, ih.2, jh.1, jh.2, Finset.union_idempotent, and_self]
  | seq _ _ ih jh => simp only [Cell.needs, Plan.needs, ih.1, jh.1, ih.2, jh.2, and_self]
  | assoc => simp only [Cell.needs, Plan.needs, Finset.union_assoc, and_self]
  | leftUnit => simp only [Cell.needs, Plan.needs, Finset.empty_union, and_self]
  | rightUnit => simp only [Cell.needs, Plan.needs, Finset.union_empty, and_self]

variable {condition : R → Prop} {price : B → ℝ≥0∞}

/-- One input plan's assumptions suffice for the whole comparison. -/
noncomputable def realize (model : Model L condition price) {p q : Plan L a b}
    (h : Structural p q) (ok : Holds condition (p.needs L)) :
    Cell4 (evaluate model p ok)
      (evaluate model q (by rw [← (needs_exact h).2]; exact ok)) :=
  evaluateCell (layout := L) (relators := noRules L)
    ⟨model, fun i => i.elim⟩ h (by rw [(needs_exact h).1]; exact ok)

namespace Raw

universe u

variable {x y : Observed.{u}}

/-- A raw path can be normalized without a catalogue. No equality test on
arbitrary probabilistic kernels is supplied. -/
def pushPath : {a b c : Observed.{u}} → Path a b → Path b c → Path a c
  | _, _, _, .identity _, tail => tail
  | _, _, _, .step t, tail => .seq (.step t) tail
  | _, _, _, .seq p q, tail => pushPath p (pushPath q tail)

def pushPathCell : {a b c : Observed.{u}} → (p : Path a b) → (tail : Path b c) →
    Cell4 (.seq p tail) (pushPath p tail)
  | _, _, _, .identity _, tail => .leftUnit tail
  | _, _, _, .step t, tail => .refl (.seq (.step t) tail)
  | _, _, _, .seq p q, tail =>
    .trans (.assoc p q tail)
      (.trans (.seq (.refl p) (pushPathCell q tail)) (pushPathCell p (pushPath q tail)))

def normalizePath (p : Path x y) : Cell4 p (pushPath p (.identity y)) :=
  .trans (.symm (.rightUnit p)) (pushPathCell p (.identity y))

def comparePaths (p q : Path x y)
    (same : pushPath p (.identity y) = pushPath q (.identity y)) : Cell4 p q :=
  .trans (normalizePath p) (.symm (same.symm ▸ normalizePath q))

/-- Explicitly exclude every semantic generator from a raw comparison. -/
def Pure : {a b : Observed.{u}} → {p q : Path a b} → Cell4 p q → Prop
  | _, _, _, _, .generator _ => False
  | _, _, _, _, .symm h => Pure h
  | _, _, _, _, .trans h k | _, _, _, _, .seq h k => Pure h ∧ Pure k
  | _, _, _, _, .refl _ | _, _, _, _, .leftUnit _ | _, _, _, _, .rightUnit _
  | _, _, _, _, .assoc .. => True

theorem pushPath_pure {z : Observed.{u}} (p : Path x y) (tail : Path y z) :
    Pure (pushPathCell p tail) := by
  induction p generalizing z with
  | identity => trivial
  | step => trivial
  | seq _ q ih jh => exact ⟨trivial, ⟨trivial, jh tail⟩, ih (pushPath q tail)⟩

theorem comparePaths_pure (p q : Path x y)
    (same : pushPath p (.identity y) = pushPath q (.identity y)) :
    Pure (comparePaths p q same) := by
  have move {s t v : Path x y} (eq : t = v) (cell : Cell4 s t) (ok : Pure cell) :
      Pure (show Cell4 s v from eq ▸ cell) := by
    subst v
    exact ok
  exact ⟨⟨trivial, pushPath_pure p _⟩,
    move same.symm (normalizePath q) ⟨trivial, pushPath_pure q _⟩⟩

theorem pure_preserves {p q : Path x y} (cell : Cell4 p q) (ok : Pure cell)
    {z : Observed.{u}} (tail : Path y z) : pushPath p tail = pushPath q tail := by
  induction cell generalizing z with
  | generator => exact False.elim ok
  | refl => rfl
  | symm _ ih => exact (ih ok tail).symm
  | trans _ _ ih jh => exact (ih ok.1 tail).trans (jh ok.2 tail)
  | seq _ _ ih jh =>
    simp only [pushPath]
    exact (ih ok.1 _).trans (congrArg (pushPath _) (jh ok.2 tail))
  | assoc => rfl
  | leftUnit => rfl
  | rightUnit => rfl

theorem pure_iff (p q : Path x y) :
    (∃ cell : Cell4 p q, Pure cell) ↔ pushPath p (.identity y) = pushPath q (.identity y) :=
  ⟨fun ⟨cell, ok⟩ => pure_preserves cell ok _,
    fun same => ⟨comparePaths p q same, comparePaths_pure p q same⟩⟩

def regroup {u v : Observed.{u}} (s : Step x y) (t : Step y u) (w : Step u v) :
    Cell4 (.seq (.seq (.step s) (.identity y)) (.seq (.step t) (.step w)))
      (.seq (.identity x) (.seq (.seq (.step s) (.step t)) (.step w))) :=
  comparePaths _ _ rfl

end Raw

namespace Test

def layout : Layout Unit Bool Empty Bool where
  source _ := ()
  target _ := ()
  needs _ := ∅
  charges t := {t}

def left : Plan layout () () := .seq (.seq (.atom true) (.identity ())) (.atom false)
def right : Plan layout () () := .seq (.identity ()) (.seq (.atom true) (.atom false))
def swapped : Plan layout () () := .seq (.atom false) (.atom true)

theorem accept : (solve left right).isSome = true := by decide
theorem reject : (solve left swapped).isSome = false := by decide
theorem same_price : left.charges layout = swapped.charges layout := by
  simp [left, swapped, Plan.charges, add_comm]

end Test

end CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.ResearchGameNormalizer
