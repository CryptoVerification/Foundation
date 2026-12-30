module

public import Foundation.Isogeny.SIKE.Public.Iteration
import Mathlib.Tactic.LinearCombination

/-!
# Additional generator conditions from §1.3.3

The two points of order two at the end of the doubling chains have
specified coordinates. For the three-power basis only the first point
descends to the ground field.
-/

@[expose] public section

open Isogeny

namespace SIKE.Public

open Isogeny.Modulus WeierstrassCurve.Affine Pair XZ

variable {F : Type} [Field F]

/-- Both affine coordinates, when the point is finite. -/
def affine : Points F → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

private theorem horizontal [DecidableEq F] (odd : (2 : F) ≠ 0) {x y : F}
    {h : (curve F).Nonsingular x y}
    (e : (2 : Nat) • Point.some _ _ h = 0) : y = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, neg_y] at e
  exact (mul_eq_zero.mp ((two_mul y).trans (add_eq_zero_iff_eq_neg.mpr e.2))).resolve_left odd

private theorem terminal [DecidableEq F] (odd : (2 : F) ≠ 0) {P Q : Points F} {a b : F × F}
    (r : Rep P a) (s : Rep Q b) (hp : (2 : Nat) • P = 0) (hq : (2 : Nat) • Q = 0)
    (na : a.2 ≠ 0) (nb : b.2 ≠ 0) (sep : a.1 * b.2 ≠ b.1 * a.2) (zero : b.1 = 0) :
    (∃ w : F, w ^ 2 = 2 ∧ affine P = some (-3 + 2 * w, 0)) ∧ affine Q = some (0, 0) := by
  cases P with
  | zero => exact False.elim (na r)
  | some x y h =>
    cases Q with
    | zero => exact False.elim (nb s)
    | some u v h' =>
      have hy := horizontal odd hp
      have hv := horizontal odd hq
      rw [Rep] at r s
      have hu := (mul_eq_zero.mp (s.symm.trans zero)).resolve_right nb
      have nx : x ≠ 0 := by
        intro e
        exact sep (by rw [r, e, zero, zero_mul, zero_mul])
      have cubic : x * (x ^ 2 + 6 * x + 1) = 0 := by
        rw [show x * (x ^ 2 + 6 * x + 1) = rhs x by unfold rhs; ring,
          ← (equation x y).mp h.1, hy, zero_pow (by decide : 2 ≠ 0)]
      have quad := (mul_eq_zero.mp cubic).resolve_left nx
      refine ⟨⟨(x + 3) / 2, ?_, ?_⟩, by rw [affine, hu, hv]⟩
      · rw [div_pow, div_eq_iff (pow_ne_zero _ odd)]
        linear_combination quad
      · rw [affine, hy, mul_div_cancel₀ _ odd]
        congr 2
        ring

variable {p k : Nat} [Modulus p] {T U : Table}

/-- The point admits both affine coordinates in the ground field. -/
def OverBase (P : Points (K p)) : Prop :=
  ∃ x y : ZMod p, affine P = some (algebraMap _ _ x, algebraMap _ _ y)

/-- Supplementary coordinate requirements on the two published pairs. -/
structure Shape (k : Nat) (h : T.Valid p) (r : U.Valid p) : Prop where
  /-- The terminal nonzero double of the first generator. -/
  first : ∃ w : K p, w ^ 2 = 2 ∧ affine (2 ^ k • h.first) = some (-3 + 2 * w, 0)
  /-- The other chain terminates at the origin of the affine chart. -/
  second : affine (2 ^ k • h.second) = some (0, 0)
  /-- P₃ is rational over the ground field. -/
  ground : OverBase r.first
  /-- Q₃ is not rational over the ground field. -/
  extension : ¬ OverBase r.second

theorem shape (h : T.Valid p) (r : U.Valid p) (ok : XZ.check p 2 k T = true)
    (origin : (iterate p 2 T.y k).1 = (0, 0))
    (real : U.x.2 = 0 ∧ U.u.2 = 0) (imaginary : U.v.2 % p ≠ 0) : Shape k h r := by
  simp only [XZ.check, XZ.separate, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := ok
  have f (i : Nat) := represents p 2 (Or.inl rfl) T.x _ h.left i
  have g (i : Nat) := represents p 2 (Or.inl rfl) T.y _ h.right i
  have hp : 2 ^ (k + 1) • h.first = 0 := at_infinity p (f _) d
  have hq : 2 ^ (k + 1) • h.second = 0 := at_infinity p (g _) e
  rw [pow_succ', mul_smul] at hp hq
  have sep := nonzero p c
  rw [read_sub, read_mul, read_mul, sub_ne_zero] at sep
  have z : read p (iterate p 2 T.y k).1 = 0 := by rw [origin, read_nat, Nat.cast_zero]
  have t := terminal (odd p) (f k) (g k) hp hq (nonzero p a) (nonzero p b) sep z
  refine ⟨t.1, t.2, ⟨U.x.1, U.u.1, ?_⟩, ?_⟩
  · simp only [Table.Valid.first, affine, Pair.read, real.1, real.2,
      QuadraticAlgebra.algebraMap_eq, Nat.cast_zero]
  · rintro ⟨x, y, eq⟩
    rw [Table.Valid.second, affine, Option.some.injEq, Prod.mk.injEq] at eq
    have im := congrArg QuadraticAlgebra.im eq.2
    rw [Pair.read, QuadraticAlgebra.algebraMap_im] at im
    exact imaginary (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp im))

end SIKE.Public
