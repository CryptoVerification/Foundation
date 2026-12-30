module

public import Foundation.Isogeny.SQIsign.Endomorphisms
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Geometric halves on the starting curve

Solve the duplication quartic by two quadratic equations in the
reciprocal coordinate. A third square root lifts the finite point.
-/

@[expose] public section

namespace SQIsign.Start

open WeierstrassCurve WeierstrassCurve.Affine Isogeny
noncomputable section

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem lift [IsAlgClosed F] (odd : (2 : F) ≠ 0) (z : F) :
    ∃ x y : F, (curve F).Nonsingular x y ∧ y ≠ 0 ∧ (x^2-1)^2 = 4*z*y^2 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (z^2+1) (by decide : 0 < 2)
  let s := z+d
  have e : s^2 = 2*z*s+1 := by unfold s; linear_combination hd
  have sn : s ≠ 0 := by intro h; rw [h] at e; simp at e
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-1) (by decide : 0 < 2)
  let x := s+b
  have f : x^2+1 = 2*s*x := by unfold x; linear_combination hb
  have xn : x ≠ 0 := by intro h; rw [h] at f; simp at f
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+x) (by decide : 0 < 2)
  have := elliptic odd
  refine ⟨x,y,equation_iff_nonsingular.mp (equation.mpr hy), ?_, ?_⟩
  · intro zero
    have a : y^2 = 2*s*x*x := by rw [hy, ← f]; ring
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero odd sn) xn) xn
      (by rw [← a, zero, zero_pow (by decide : 2 ≠ 0)])
  · rw [hy]
    linear_combination (x^2 + 1 + 2*s*x - 4*z*x)*f + 4*x^2*e

private theorem double (odd : (2 : F) ≠ 0) {x y z : F}
    (h : (curve F).Nonsingular x y) (hy : y ≠ 0) (rel : (x^2-1)^2 = 4*z*y^2) :
    ∃ v : F, ∃ k : (curve F).Nonsingular z v,
      (2 : Nat) • Point.some x y h = Point.some z v k := by
  have hn : y ≠ (curve F).negY x y := by
    simp only [negY, curve, zero_mul, sub_zero]
    exact fun e => mul_ne_zero odd hy (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)
  have eq : (curve F).addX x x ((curve F).slope x x y y) = z := by
    rw [addX, slope_of_Y_ne rfl hn]
    simp only [curve, zero_mul, mul_zero, sub_zero, add_zero, negY, sub_neg_eq_add, ← two_mul]
    field_simp
    linear_combination rel - 8*x*(equation.mp h.1)
  rw [two_smul, Point.add_self_of_Y_ne hn]
  subst z
  exact ⟨_, _, rfl⟩

theorem divisible [IsAlgClosed F] (odd : (2 : F) ≠ 0) :
    Function.Surjective fun P : Points F => (2 : Nat) • P := by
  intro P
  cases P with
  | zero => exact ⟨0, smul_zero _⟩
  | some z w h =>
    obtain ⟨x,y,k,hy,rel⟩ := lift odd z
    obtain ⟨v,r,hr⟩ := double odd k hy rel
    rcases (Point.X_eq_iff (h₁ := r) (h₂ := h)).mp rfl with e | e
    · exact ⟨_, hr.trans e⟩
    · exact ⟨-Point.some _ _ k, by simp only [smul_neg, hr, e, neg_neg]⟩

/-- Over an algebraically closed field only the geometric Frobenius identity
is required to extend the explicit maps to the whole integral order. -/
theorem geometric [IsAlgClosed F] {p : Nat} [Modulus p] [CharP F p]
    (frob : (pi (F := F) p).hom * (pi p).hom = -(p : AddMonoid.End (Points F))) :
    ∃ (u : F) (hu : u^2 = -1) (ρ : Quat.order p →+* AddMonoid.End (Points F)),
      ρ (Quat.i p) = (rotation p hu).hom ∧ ρ (Quat.j p) = (pi p).hom := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (by decide : 0 < 2)
  exact ⟨u,hu, action hu (divisible (odd p)) frob⟩

end
end SQIsign.Start
