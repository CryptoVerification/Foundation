module

public import Foundation.Isogeny.OSIDH.Prime
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Endomorphism actions on geometric points

The embedding acts on points over the algebraic closure. The two directions
of a split prime are the eigenspaces for the two chosen roots. Their
intersection is trivial since the root difference is prime to q.
-/

@[expose] public section

namespace OSIDH.Gaussian

open scoped Classical
noncomputable section

variable {K : Type} [Field K] {f : ℕ}

/-- Geometric points of a model over the field of public invariants. -/
abbrev Points (W : WeierstrassCurve K) :=
  (W.baseChange (AlgebraicClosure K)).toAffine.Point

/-- An orientation on geometric points. Geometric realizability of the supplied
endomorphisms and isogenies is a separate condition on an arithmetic backend. -/
structure Oriented (f : ℕ) (K : Type) [Field K] where
  /-- Elliptic model. -/
  model : WeierstrassCurve K
  /-- Nonsingularity certificate. -/
  [elliptic : model.IsElliptic]
  /-- Positive characteristic. -/
  positive : 0 < ringChar K
  /-- No nonzero geometric point of order p. -/
  supersingular : ∀ x : Points model, ringChar K • x = 0 → x = 0
  /-- Action of the specified order on geometric points. -/
  orient : Order f →+* AddMonoid.End (Points model)
  /-- The orientation is an embedding. -/
  faithful : Function.Injective orient

attribute [instance] Oriented.elliptic

namespace Oriented

variable (W : Oriented f K)

/-- Public invariant with the orientation removed. -/
def j := W.model.j

/-- Image of the chosen order generator f·i. -/
def generator := W.orient Zsqrtd.sqrtd

theorem square (x : Points W.model) : W.generator (W.generator x) = -((f ^ 2 : ℕ) • x) := by
  have h : W.generator * W.generator = -((f ^ 2 : ℕ) : AddMonoid.End (Points W.model)) := by
    rw [generator, ← map_mul, Zsqrtd.dmuld, map_intCast, Int.cast_neg, Int.cast_natCast]
  have e := congrArg (fun t : AddMonoid.End (Points W.model) => t x) h
  change W.generator (W.generator x) = -(((f ^ 2 : ℕ) : AddMonoid.End (Points W.model)) x) at e
  rwa [AddMonoid.End.natCast_apply] at e

/-- Eigenspace condition for the selected or conjugate horizontal ideal. -/
def kernel (s : Prime f) (negative : Bool) (x : Points W.model) : Prop :=
  s.q • x = 0 ∧ W.generator x = if negative then -((f * s.a) • x) else (f * s.a) • x

theorem kernel_iff (s : Prime f) (b : Bool) (x : Points W.model) :
    W.kernel s b x ↔ s.q • x = 0 ∧
      W.orient (Zsqrtd.sqrtd - if b then -((f * s.a : ℕ) : Order f)
        else ((f * s.a : ℕ) : Order f)) x = 0 := by
  apply and_congr_right
  intro _
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_neg, map_natCast]
  · change W.generator x = _ ↔ W.generator x -
      ((↑(f * s.a) : AddMonoid.End (Points W.model)) x) = 0
    rw [sub_eq_zero, AddMonoid.End.natCast_apply]
  · change W.generator x = _ ↔ W.generator x -
      -((↑(f * s.a) : AddMonoid.End (Points W.model)) x) = 0
    rw [sub_eq_zero, AddMonoid.End.natCast_apply]

theorem separate (s : Prime f) (x : Points W.model)
    (h : W.kernel s false x) (k : W.kernel s true x) : x = 0 := by
  have h1 : (f * s.a) • x = -((f * s.a) • x) := h.2.symm.trans k.2
  have h2 : (2 * f * s.a) • x = 0 := by
    rw [mul_assoc, mul_smul, two_smul]
    exact eq_neg_iff_add_eq_zero.mp h1
  have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.1
  have e := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
  have hc := Nat.dvd_gcd d e
  rw [s.distinct.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at hc
  exact hc

end Oriented
end
end OSIDH.Gaussian
