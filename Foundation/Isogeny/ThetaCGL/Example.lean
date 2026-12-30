module

public import Foundation.Isogeny.ThetaCGL.Security
public import Foundation.Isogeny.CGL.Hasse
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A complete arithmetic example over the field with 49 elements

This characteristic contains an exceptional supersingular vertex. The
normalization and kernel-labelled theorems still apply. The example is
only a functional test.
-/

@[expose] public section

namespace ThetaCGL.Example

open Polynomial

/-- The quadratic field with i² = -1 over the integers modulo seven. -/
abbrev K := QuadraticAlgebra (ZMod 7) (-1) 0

/-- Primality of the base characteristic. -/
scoped instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Irreducibility of the quadratic. -/
scoped instance nonsquare : Fact (∀ r : ZMod 7, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩

/-- Enumerate field elements by pairs of coefficients. -/
scoped instance finite : Fintype K :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm

/-- The field has characteristic seven. -/
scoped instance characteristic : CharP K 7 :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 7) K) 7 (by decide)

theorem order : Fintype.card K = ringChar K ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, ZMod.card,
    ringChar.eq K 7]
  rfl

private theorem odd : ringChar K ≠ 2 := by rw [ringChar.eq K 7]; decide

private noncomputable def cubic (a b : K) : K[X] := X * (X ^ 2 + X * C a + C b)

private theorem middle (a b : K) : (cubic a b ^ 3).coeff 6 = a ^ 3 + 6 * a * b := by
  have e : (X ^ 2 + X * C a + C b) ^ 3 =
      X ^ 6 + X ^ 5 * C (3 * a) + X ^ 4 * C (3 * b + 3 * a ^ 2) +
      X ^ 3 * C (a ^ 3 + 6 * a * b) + X ^ 2 * C (3 * b ^ 2 + 3 * a ^ 2 * b) +
      X * C (3 * a * b ^ 2) + C (b ^ 3) := by
    simp only [map_add, map_mul, map_ofNat, map_pow]
    ring
  rw [cubic, mul_pow, show 6 = 3 + 3 by rfl, coeff_X_pow_mul, e]
  simp only [coeff_add, coeff_mul_C, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private theorem constraint (s u : K) :
    (cubic (legendre s u).a (legendre s u).b ^ 3).coeff 6 =
      -(s ^ 3) * (u + 1) * (u - 2) * (u - 4) := by
  rw [middle]
  simp only [legendre]
  have h : (7 : K) = 0 := by decide
  linear_combination s ^ 3 * (u + 1) * (1 - 2 * u) * h

theorem classify (s u : K) (hs : s ≠ 0) (reg : (legendre s u).Regular) :
    CGL.Valid (legendre s u) ↔ u = -1 ∨ u = 2 ∨ u = 4 := by
  let E := legendre s u
  have deg : (cubic E.a E.b).natDegree ≤ 3 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    suffices (X ^ 2 + X * C E.a + C E.b).natDegree ≤ 2 by omega
    refine natDegree_add_le_of_degree_le ?_ (by simp)
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans ?_)
    simp
  have ht := CGL.trace_norm (n := 3) E (ringChar.eq K 7) order (cubic E.a E.b) 0 deg (by
    intro x
    simp only [cubic, eval_mul, eval_add, eval_pow, eval_X, eval_C, add_zero, CGL.Curve.rhs]
    ring)
  unfold E at ht
  rw [constraint] at ht
  rw [CGL.Valid, and_iff_right reg, ringChar.eq K 7, ← CharP.intCast_eq_zero_iff K 7 _, ht]
  simp [hs, ringChar.eq K 7, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc]

/-- Lexicographic list of all coefficient pairs. -/
def elements : List K :=
  (List.finRange 7).flatMap fun i : Fin 7 =>
    (List.finRange 7).map fun j : Fin 7 => ⟨i, j⟩

theorem full (z : K) : z ∈ elements := by
  rw [elements, List.mem_flatMap]
  refine ⟨z.re, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨z.im, List.mem_finRange _, rfl⟩

/-- Reference square root by finite enumeration. -/
def sqrt (x : K) : K := CGL.search elements ⟨0, -x⟩

theorem parameters : Parameters sqrt := by
  refine ⟨odd, order, ?_⟩
  intro t s ok
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero odd
  have hv := valid_move odd ok.2.2 (legendre_roots _ _).value
  rw [ok.1.quotient] at hv
  have he := (classify _ _ (mul_ne_zero ok.2.1 (ok.1.scale h2)) hv.1).mp hv
  obtain ⟨y, hy⟩ : ∃ y : K, y ^ 2 = 1 - normalize t ^ 4 := by
    rcases he with he | he | he
    · exact ⟨3, by rw [he]; decide⟩
    · exact ⟨⟨0, 1⟩, by rw [he]; decide⟩
    · exact ⟨2, by rw [he]; decide⟩
  have e : (t.1 ^ 2 * y) ^ 2 = radicand t := by
    rw [mul_pow, hy, normalize, radicand, plus, minus]
    have := ok.1.1
    field_simp
    ring
  have h := CGL.search_root elements full (CGL.Curve.mk 0 (-radicand t))
    ⟨t.1 ^ 2 * y, by simp [e]⟩
  simpa only [sqrt, zero_mul, add_zero, ← sub_eq_add_neg, sub_eq_zero] using h

/-- Starting theta point. -/
def initial : Point K := (1, 2)

theorem valid : State initial 1 := by
  have h : Regular initial := by
    exact ⟨by decide, by decide, by decide, by decide⟩
  have good := h.parameter (Ring.two_ne_zero odd)
  refine ⟨h, one_ne_zero, (classify _ _ one_ne_zero
    (legendre_regular one_ne_zero good.1 good.2)).mpr (Or.inr (Or.inr ?_))⟩
  rw [lambda, div_pow, div_eq_iff (pow_ne_zero _ h.2.2.1)]
  decide

theorem unique : Function.Injective (kernels sqrt initial 1) :=
  parameters.injective valid

end ThetaCGL.Example
