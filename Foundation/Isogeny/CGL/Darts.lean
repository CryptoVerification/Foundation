module

public import Foundation.Isogeny.CGL.Exceptional
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial certificate for the torsion interface

In characteristic p = 4k+1 trace divisibility depends only on the oriented
edge u. Field implementations can certify their root choice on zeros of
one degree-k polynomial rather than checking all pointed curve equations.
-/

@[expose] public section

namespace CGL

open Polynomial Finset

variable {F : Type} [Field F]

/-- Normalized Hasse polynomial of a pointed two-isogeny. -/
def hasse (k : Nat) (u : F) : F :=
  ∑ i ∈ range (k + 1), u ^ (k - i) * ((2 * k - i).choose i : F) * ((2 * k).choose i : F)

private theorem linear (a b : F) (n j : Nat) (hj : j ≤ n) :
    ((X * C a + C b) ^ n).coeff j = a ^ j * b ^ (n - j) * (n.choose j : F) := by
  rw [add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow]
  rw [sum_eq_single j]
  · rw [if_pos rfl, one_mul]
  · intro i _ hi
    simp only [if_neg (Ne.symm hi), zero_mul]
  · exact fun h => False.elim (h (mem_range.mpr (by omega)))

private theorem middle (k : Nat) (E : Curve F) (hb : E.b ≠ 0) :
    ((X ^ 2 + (X * C E.a + C E.b)) ^ (2 * k)).coeff (2 * k) =
      E.b ^ k * hasse k E.dart := by
  rw [add_pow, finsetSum_coeff, hasse, mul_sum]
  simp only [← pow_mul, coeff_mul_natCast, coeff_X_pow_mul']
  rw [← sum_subset (range_mono (show k + 1 ≤ 2 * k + 1 by omega))]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [if_pos (by omega), linear _ _ _ _ (by omega),
      show 2 * k - i - (2 * k - 2 * i) = i by omega,
      show 2 * k - 2 * i = 2 * (k - i) by omega, pow_mul, Curve.dart, div_pow,
      Nat.choose_symm (show i ≤ 2 * k - i by omega) |>.symm,
      show 2 * k - i - i = 2 * (k - i) by omega]
    have e : E.b ^ k = E.b ^ (k - i) * E.b ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [e]
    field_simp
  · intro i _ hi
    rw [mem_range] at hi
    rw [if_neg (by omega), zero_mul]

variable [Fintype F] [DecidableEq F]

theorem valid_iff {k : Nat} (hp : ringChar F = 4 * k + 1)
    (hq : Fintype.card F = ringChar F ^ 2) (E : Curve F) (reg : E.Regular) :
    Valid E ↔ hasse k E.dart = 0 := by
  let f := X * (X ^ 2 + (X * C E.a + C E.b))
  have deg : f.natDegree ≤ 3 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    suffices (X ^ 2 + (X * C E.a + C E.b)).natDegree ≤ 2 by omega
    refine natDegree_add_le_of_degree_le (by rw [natDegree_X_pow]) ?_
    refine natDegree_add_le_of_degree_le (natDegree_mul_le.trans ?_) (by simp)
    simp
  have eq := trace_norm (n := 2 * k) E (by omega) hq f 0 deg (by
    intro x
    simp only [f, Curve.rhs, add_zero, eval_add, eval_mul, eval_X, eval_pow, eval_C]
    ring)
  have e : (f ^ (2 * k)).coeff (2 * (2 * k)) = E.b ^ k * hasse k E.dart := by
    unfold f
    rw [mul_pow, two_mul (2 * k), coeff_X_pow_mul, middle k E reg.1]
  rw [Valid, and_iff_right reg, ← CharP.intCast_eq_zero_iff F _ _, eq, e]
  constructor
  · intro h
    by_contra hn
    have hm := mul_ne_zero (pow_ne_zero k reg.1) hn
    exact mul_ne_zero hm (pow_ne_zero _ hm) h
  · intro h
    rw [h, mul_zero, zero_mul]

/-- Select a root from the scale-invariant edge label. -/
def fromDart (select : F → F) (E : Curve F) : F := E.a * select E.dart

/-- Certify one entry for each root of the normalized polynomial. -/
theorem of_darts {k : Nat} (hp : ringChar F = 4 * k + 1)
    (modulus : ringChar F % 12 = 1) (hq : Fintype.card F = ringChar F ^ 2)
    (select : F → F)
    (table : ∀ u, hasse k u = 0 → u * (select u ^ 2 + select u) + 1 = 0) :
    Parameters (fromDart select) := by
  refine ⟨by omega, hq, fun _ v => v.nonexceptional modulus hq, ?_⟩
  intro E v
  have h := table E.dart ((valid_iff hp hq E v.1).mp v)
  let z := select E.dart
  have e : E.dart * E.b = E.a ^ 2 := div_mul_cancel₀ _ v.1.1
  change (E.a * z) ^ 2 + E.a * (E.a * z) + E.b = 0
  calc
    _ = E.b * (E.dart * (z ^ 2 + z) + 1) := by
      rw [mul_add, ← mul_assoc E.b, mul_comm E.b E.dart, e]
      ring
    _ = 0 := by rw [show E.dart * (z ^ 2 + z) + 1 = 0 from h, mul_zero]

end CGL
