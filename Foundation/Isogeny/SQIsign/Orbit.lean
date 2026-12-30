module

public import Foundation.Isogeny.SQIsign.Montgomery
public import Foundation.Isogeny.CGL.Curve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The six Montgomery coefficients in Algorithm 4.126

The cubic for the squared coefficients factors with multiplicity.
This handles repeated candidates at special j-invariants.
-/

@[expose] public section

namespace SQIsign.Theta

variable {F : Type} [Field F] {a b i : F}

def mont (a b : F) := 2*(a^4+b^4) / (b^4-a^4)

structure Regular (a b : F) : Prop where
  odd : (2 : F) ≠ 0
  left : a ≠ 0
  right : b ≠ 0
  diff : b^4 ≠ a^4

theorem Regular.smooth (h : Regular a b) : mont a b ^ 2 ≠ 4 := by
  classical
  exact (Theta.smooth (A := 2*(a^4+b^4)) (C := b^4-a^4)
    h.odd h.left h.right (by simp [coefficient, h.diff])).2

private theorem factors (h : Regular a b) : a^2+b^2 ≠ 0 ∧ a^2-b^2 ≠ 0 := by
  have ne : (a^2+b^2)*(a^2-b^2) ≠ 0 := by
    intro eq
    apply h.diff
    linear_combination -eq
  exact mul_ne_zero_iff.mp ne

theorem Regular.next (h : Regular a b) : Regular (a+b) (a-b) := by
  have f := factors h
  have e : (a+b)*(a-b) ≠ 0 := by rw [← sq_sub_sq]; exact f.2
  refine ⟨h.odd, (mul_ne_zero_iff.mp e).1, (mul_ne_zero_iff.mp e).2, ?_⟩
  apply sub_ne_zero.mp
  rw [show (a-b)^4-(a+b)^4 = -(2^3*a*b*(a^2+b^2)) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.odd)
    h.left) h.right) f.1)

theorem Regular.rotate (h : Regular a b) (hi : i^2 = -1) : Regular a (i*b) := by
  have ni : i ≠ 0 := by rintro rfl; simp at hi
  refine ⟨h.odd,h.left,mul_ne_zero ni h.right,?_⟩
  rw [mul_pow, show i^4 = 1 by rw [show 4 = 2*2 by decide, pow_mul, hi]; simp, one_mul]
  exact h.diff

private theorem next_sq (h : Regular a b) :
    mont (a+b) (a-b) ^ 2 =
      (a^4 + 6*a^2*b^2 + b^4)^2 / (2^2 * a^2 * b^2 * (a^2+b^2)^2) := by
  have odd := h.odd
  have left := h.left
  have right := h.right
  have sum := (factors h).1
  have ne := sub_ne_zero.mpr h.next.diff
  unfold mont
  field_simp
  ring

private theorem rotated (h : Regular a b) (hi : i^2 = -1) :
    mont (a+i*b) (a-i*b) ^ 2 =
      (a^4 - 6*a^2*b^2 + b^4)^2 / (-(2^2 * a^2 * b^2 * (a^2-b^2)^2)) := by
  rw [next_sq (h.rotate hi), mul_pow, mul_pow i b 4, hi,
    show i^4 = 1 by rw [show 4 = 2*2 by decide, pow_mul, hi]; simp]
  ring

set_option maxHeartbeats 800000 in
private theorem relations (h : Regular a b) (hi : i^2 = -1) :
    let x := mont a b ^ 2 - 3
    let y := mont (a+b) (a-b) ^ 2 - 3
    let z := mont (a+i*b) (a-i*b) ^ 2 - 3
    y + z = -x ∧ (x-1)*y*z = -x^2 := by
  have odd := h.odd
  have left := h.left
  have right := h.right
  have sum := (factors h).1
  have diff := (factors h).2
  have ne := sub_ne_zero.mpr h.diff
  dsimp only
  rw [next_sq h, rotated h hi]
  unfold mont
  constructor <;> field_simp <;> ring

private theorem roots {x y z t : F} (rel : y + z = -x) (prod : (x-1)*y*z = -x^2)
    (hx : x-1 ≠ 0) :
    t^3*(x-1) = x^3*(t-1) ↔ t = x ∨ t = y ∨ t = z := by
  have e : t^3*(x-1) - x^3*(t-1) = (x-1)*(t-x)*((t-y)*(t-z)) := by
    linear_combination (t-x)*t*(x-1)*rel - (t-x)*prod
  rw [← sub_eq_zero, e, mul_assoc, mul_eq_zero, or_iff_right hx, mul_eq_zero,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Positive representatives first, then their negatives, with duplicates retained. -/
def candidates (a b i : F) : Fin 6 → F
  | 0 => mont a b
  | 1 => mont (a+b) (a-b)
  | 2 => mont (a+i*b) (a-i*b)
  | 3 => -mont a b
  | 4 => -mont (a+b) (a-b)
  | 5 => -mont (a+i*b) (a-i*b)

theorem regular_candidates (h : Regular a b) (hi : i^2 = -1) (j : Fin 6) :
    candidates a b i j ^ 2 ≠ 4 := by
  fin_cases j
  · exact h.smooth
  · exact h.next.smooth
  · exact (h.rotate hi).next.smooth
  · simpa [candidates] using h.smooth
  · simpa [candidates] using h.next.smooth
  · simpa [candidates] using (h.rotate hi).next.smooth

/-- The six coefficients exhaust every nonsingular Montgomery representative
of the given j-invariant, even when some roots coincide. -/
theorem orbit (h : Regular a b) (hi : i^2 = -1) {w : F} (hw : w^2 ≠ 4) :
    CGL.vertex (w^2) = CGL.vertex (mont a b ^ 2) ↔ ∃ j, w = candidates a b i j := by
  have nz : (256 : F) ≠ 0 := by rw [show (256 : F) = 2^8 by ring]; exact pow_ne_zero _ h.odd
  have rel := relations h hi
  have x := sub_ne_zero.mpr h.smooth
  have eq (u : F) : u - 4 = u - 3 - 1 := by ring
  rw [CGL.vertex, CGL.vertex, div_eq_div_iff (sub_ne_zero.mpr hw) x,
    mul_assoc, mul_assoc, mul_right_inj' nz, eq, eq (w^2)]
  rw [roots rel.1 rel.2 (by rwa [← eq]), sub_left_inj, sub_left_inj, sub_left_inj,
    sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ((e|e)|(e|e)|(e|e))
    · exact ⟨0,e⟩
    · exact ⟨3,e⟩
    · exact ⟨1,e⟩
    · exact ⟨4,e⟩
    · exact ⟨2,e⟩
    · exact ⟨5,e⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [candidates]

end SQIsign.Theta
