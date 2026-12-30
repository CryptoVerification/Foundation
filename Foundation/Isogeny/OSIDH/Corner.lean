module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Completing one square on the modular graph

Two specializations of modular polynomials give the missing invariant. The
reference algorithm accepts only a linear gcd and propagates failure otherwise.
-/

@[expose] public section

namespace OSIDH

open Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

/-- Compute the root of a degree-one polynomial. -/
def linear (f : K[X]) : Option K :=
  if f.natDegree = 1 then some (-f.coeff 0 / f.coeff 1) else none

private theorem leading {f : K[X]} (h : f.natDegree = 1) : f.coeff 1 ≠ 0 := by
  rw [← h, coeff_natDegree, leadingCoeff_ne_zero]
  intro he
  simp [he] at h

theorem linear_iff {f : K[X]} {x : K} :
    linear f = some x ↔ f.natDegree = 1 ∧ f.IsRoot x := by
  rw [linear]
  split
  next h =>
    rw [Option.some.injEq, div_eq_iff (leading h), IsRoot.def]
    conv_rhs =>
      rhs
      lhs
      rw [eq_X_add_C_of_natDegree_le_one h.le, eval_add, eval_mul, eval_C, eval_X, eval_C]
    rw [and_iff_right h, mul_comm x]
    exact ⟨fun he => by rw [← he, neg_add_cancel], neg_eq_of_add_eq_zero_left⟩
  next h => simp [h]

/-- Complete a square using only its public neighboring invariants. -/
def corner (f g : K[X]) : Option K := linear (EuclideanDomain.gcd f g)

theorem corner_iff {f g : K[X]} {x : K} :
    corner f g = some x ↔
      (EuclideanDomain.gcd f g).natDegree = 1 ∧ f.IsRoot x ∧ g.IsRoot x := by
  simp only [corner, linear_iff, ← dvd_iff_isRoot]
  exact and_congr_right fun _ => ⟨fun h =>
    ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _), h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
    fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

theorem reject (f g : K[X]) :
    corner f g = none ↔ (EuclideanDomain.gcd f g).natDegree ≠ 1 := by
  simp [corner, linear]

end
end OSIDH
