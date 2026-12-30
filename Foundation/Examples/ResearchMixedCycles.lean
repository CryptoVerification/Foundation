module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedLocal
public import Foundation.Crypto.Logic.Polygraph.ResearchMixedObstruction

meta import Foundation.Crypto.Logic.Polygraph.ResearchMixedLocal
meta import Foundation.Crypto.Logic.Polygraph.ResearchMixedObstruction

/-!
# An executable comparison on the unbounded family
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles
open Foundation.Logic.Polygraph
open MixedCompletion.FiniteInput

variable {I : Type} {size : I → Nat} {P : HigherBasis (rules (catalog size))}
variable {a b : Port sig} {x y : Circuit sig a b}

def width {a b : Port sig} : {x y : Circuit sig a b} →
    {p q : Walk size x y} → PresentedCell P p q → Nat
  | _, _, p, q, .generator _ => max (len size p) (len size q)
  | _, _, _, _, .symm c | _, _, _, _, .inverse c => width c
  | _, _, _, _, .trans c d | _, _, _, _, .comp c d => max (width c) (width d)
  | _, _, _, _, _ => 0

theorem small_invariant (n : Nat) {p q : Walk size x y} (c : PresentedCell P p q)
    (h : 2 * width c ≤ n) : turns size n p = turns size n q := by
  induction c with
  | generator g =>
    rw [width] at h
    exact short_equal size n _ _ (by omega)
  | trans _ _ ih jh | comp _ _ ih jh =>
    rw [width] at h
    have one := ih (by omega)
    have two := jh (by omega)
    first | omega | simp only [turns]; omega
  | symm _ ih | inverse _ ih =>
    rw [width] at h
    have one := ih h
    first | omega | simp only [turns]; omega
  | _ => first | omega | simp only [turns]; omega

theorem closed (n : Nat) : node n 0 = node n (n + 1) :=
  congrArg (raw n) ((Nat.zero_mod _).trans (Nat.mod_self _).symm)

def trivialRoute (i : I) :
    Walk size (node (size i) 0) (node (size i) (size i + 1)) :=
  Track.ofEq (closed (size i))

theorem ofEq_zero (n : Nat) (h : x = y) :
    turns size n (Track.ofEq h) = 0 := by cases h; rfl

theorem necessary (i : I)
    (cell : PresentedCell P (around size i (size i + 1) le_rfl) (trivialRoute i)) :
    size i < 2 * width cell := by
  by_contra! small
  have h := small_invariant (size i) cell small
  rw [around_value, trivialRoute, ofEq_zero] at h
  omega

local instance atomEq : DecidableEq sig.PortAtom := inferInstanceAs (DecidableEq Unit)

def certify (n : Nat) :
    PresentedCell (MixedCompletion.FiniteInput.basis (catalog id)) (around id n (n + 1) le_rfl) (trivialRoute n) :=
  MixedCompletion.FiniteInput.generate _ _

theorem exceeds (k : Nat) : k < width (certify (2*k)) := by
  have h : 2*k < 2 * width (certify (2*k)) := necessary (2*k) (certify (2*k))
  omega

/-- info: [(1, 1, 36), (3, 3, 48), (5, 5, 60), (7, 7, 72)] -/
#guard_msgs in
#eval [0, 2, 4, 6].map fun n =>
  (n + 1, width (certify n), PresentedCell.constructorCount (certify n))

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles
