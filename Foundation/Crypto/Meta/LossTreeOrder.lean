module

public import Foundation.Crypto.Meta.LossTree
public import Foundation.Crypto.Semantics.Asymptotic.AdvantageBoundOrder

/-!
# Ordering and combining loss expressions

A preorder on loss expressions. Different syntax may evaluate to the same function. Both the
expression and every argument to substitution are monotone in this order.
-/

@[expose] public section

namespace CryptoLogic.LossTree
open scoped ENNReal

variable {k m : Nat}

theorem eval_mono (t : LossTree k) {ε δ : Fin k → Nat → ℝ≥0∞}
    (h : ε ≤ δ) (n) : t.eval ε n ≤ t.eval δ n := by
  induction t with
  | hypothesis i => exact h i n
  | unary b _ ih => exact b.monotone n ih
  | binary l r _ _ ih jh => exact add_le_add (l.monotone n ih) (r.monotone n jh)

instance : Preorder (LossTree k) := Preorder.lift eval

theorem le_iff (p q : LossTree k) :
    p ≤ q ↔ ∀ ε n, p.eval ε n ≤ q.eval ε n := Iff.rfl

/-- The trees give equal bounds for every assignment of input profiles and every parameter. -/
def sameBounds (p q : LossTree k) : Prop := ∀ ε n, p.eval ε n = q.eval ε n

theorem sameBounds_iff (p q : LossTree k) : p.sameBounds q ↔ p ≤ q ∧ q ≤ p := by
  constructor
  · intro h
    exact ⟨fun ε n => (h ε n).le, fun ε n => (h ε n).ge⟩
  · rintro ⟨h, g⟩ ε n
    exact le_antisymm (h ε n) (g ε n)

theorem unary_mono {f g : AdvantageBound} {p q : LossTree k}
    (outer : f ≤ g) (arg : p ≤ q) : p.unary f ≤ q.unary g :=
  fun ε n => (outer n (p.eval ε n)).trans (g.monotone n (arg ε n))

theorem binary_mono {f g u v : AdvantageBound} {p q s t : LossTree k}
    (left : f ≤ g) (right : u ≤ v) (l : p ≤ q) (r : s ≤ t) :
    binary f u p s ≤ binary g v q t :=
  fun ε n => add_le_add (unary_mono left l ε n) (unary_mono right r ε n)

theorem substitute_mono {p q : LossTree k} {f g : Fin k → LossTree m}
    (outer : p ≤ q) (args : f ≤ g) : p.substitute f ≤ q.substitute g := by
  intro ε n
  rw [eval_substitute, eval_substitute]
  exact (outer _ n).trans (q.eval_mono (fun i t => args i ε t) n)

/-- Substituting the same proof in several positions keeps all occurrences. -/
def plug (f : Fin k → LossTree m) : LossTree k →o LossTree m where
  toFun p := p.substitute f
  monotone' := fun _ _ h => substitute_mono h le_rfl

/-- Add the two bounds without applying an extra loss to either branch. -/
def sum (p q : LossTree k) := binary AdvantageBound.id AdvantageBound.id p q

theorem shared_le_separate {f : AdvantageBound} (h : f.Subadditive) (p q : LossTree k) :
    unary f (sum p q) ≤ sum (unary f p) (unary f q) :=
  fun ε n => h n (p.eval ε n) (q.eval ε n)

theorem affine_separate (a : Nat → Nat) (δ : Nat → ℝ≥0∞) (p q : LossTree k)
    (ε : Fin k → Nat → ℝ≥0∞) (n : Nat) :
    (sum (unary (.affine a δ) p) (unary (.affine a δ) q)).eval ε n =
      (unary (.affine a δ) (sum p q)).eval ε n + δ n :=
  AdvantageBound.affine_split a δ n (p.eval ε n) (q.eval ε n)

theorem affine_zero_same (a : Nat → Nat) (p q : LossTree k) :
    sameBounds (unary (.affine a 0) (sum p q))
      (sum (unary (.affine a 0) p) (unary (.affine a 0) q)) :=
  fun ε n => AdvantageBound.affine_zero_add a n (p.eval ε n) (q.eval ε n)

end CryptoLogic.LossTree
