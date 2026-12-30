module

public import Foundation.Isogeny.SQIsign.Theta
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Theta-to-Montgomery conversion, Algorithms 4.126 and 4.129

The six matrices have a common second row up to a nonzero multiplier.
This gives validity for any index returned by the coefficient comparison.
-/

@[expose] public section

namespace SQIsign.Theta

variable {F : Type} [Field F]

/-- Rows (r,s) and (-kb,ka) of the matrix for the null point (a,b). -/
structure Chart (F : Type) where
  a : F
  b : F
  r : F
  s : F
  k : F

def Chart.apply (N : Chart F) (P : F × F) : F × F :=
  (N.r*P.1 + N.s*P.2, N.k*(N.a*P.2 - N.b*P.1))

def Chart.Valid (N : Chart F) := N.k ≠ 0 ∧ N.r*N.a + N.s*N.b ≠ 0

theorem Chart.infinity {N : Chart F} (h : N.Valid) :
    (N.apply (N.a,N.b)).1 ≠ 0 ∧ (N.apply (N.a,N.b)).2 = 0 := by
  exact ⟨h.2, by simp [apply, mul_comm]⟩

theorem Chart.nonzero {N : Chart F} (h : N.Valid) {P : F × F} (ne : P ≠ (0,0)) :
    N.apply P ≠ (0,0) := by
  intro eq
  obtain ⟨x,z⟩ := Prod.mk.inj eq
  have v := (mul_eq_zero.mp z).resolve_left h.1
  apply ne
  apply Prod.ext
  · change P.1 = 0
    apply mul_left_cancel₀ h.2
    linear_combination N.a*x - N.s*v
  · change P.2 = 0
    apply mul_left_cancel₀ h.2
    linear_combination N.b*x + N.r*v

/-- The six choices in the order used by the comparison loop. -/
def chart (a b i : F) (j : Fin 6) : Chart F :=
  match j with
  | 0 => ⟨a,b,b,a,1⟩
  | 1 => ⟨a,b,a,-b,-1⟩
  | 2 => ⟨a,b,a,b,-i⟩
  | 3 => ⟨a,b,b,a,-1⟩
  | 4 => ⟨a,b,a,-b,1⟩
  | 5 => ⟨a,b,a,b,i⟩

theorem charts {a b i : F} (odd : (2 : F) ≠ 0) (hi : i^2 = -1)
    (ha : a ≠ 0) (hb : b ≠ 0) (diff : b^4 ≠ a^4) (j : Fin 6) :
    (chart a b i j).Valid := by
  have nz : i ≠ 0 := by rintro rfl; simp at hi
  have double : b*a + a*b ≠ 0 := by
    rw [mul_comm b a, ← two_mul]
    exact mul_ne_zero odd (mul_ne_zero ha hb)
  have both := mt (fun h : (a*a + -b*b) * (a*a + b*b) = 0 => by
    show b^4 = a^4
    linear_combination -h) diff
  have pair := mul_ne_zero_iff.mp both
  fin_cases j
  · exact ⟨one_ne_zero, double⟩
  · exact ⟨neg_ne_zero.mpr one_ne_zero, pair.1⟩
  · exact ⟨neg_ne_zero.mpr nz, pair.2⟩
  · exact ⟨neg_ne_zero.mpr one_ne_zero, double⟩
  · exact ⟨one_ne_zero, pair.1⟩
  · exact ⟨nz, pair.2⟩

variable [DecidableEq F]

/-- The point evaluation with the two precomputed matrices, including rejects. -/
def evaluate (dual : Bool) (N M : Chart F) (P : Point F) :=
  (split (convert dual P)).map fun t => (N.apply t.1, M.apply t.2)

private theorem nonzero {P : Point F} {a b : F × F} (out : split P = some (a,b)) :
    a ≠ (0,0) ∧ b ≠ (0,0) := by
  unfold split at out
  split_ifs at out <;> cases out <;> simp_all

theorem evaluate_valid {dual : Bool} {N M : Chart F} {P : Point F} {U V : F × F}
    (left : N.Valid) (right : M.Valid) (out : evaluate dual N M P = some (U,V)) :
    U ≠ (0,0) ∧ V ≠ (0,0) := by
  obtain ⟨⟨a,b⟩, h, eq⟩ := Option.map_eq_some_iff.mp out
  cases eq
  exact ⟨Chart.nonzero left (nonzero h).1, Chart.nonzero right (nonzero h).2⟩

end SQIsign.Theta
