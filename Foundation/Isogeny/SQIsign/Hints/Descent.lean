module

public import Foundation.Isogeny.SQIsign.Hints.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two-descent for the deterministic SQIsign pair

Working on the affine group, the first two points and their sum are
shown not to be doubles. This is the independence test before removing
the odd cofactor and lowering the requested precision.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus WeierstrassCurve.Affine

variable {p : Nat} [Modulus p] {A x y u v r s : K p}

/-- The two roots of the quadratic factor. -/
structure Split (A r s : K p) : Prop where
  /-- Sum of the roots. -/
  sum : r + s = -A
  /-- Product of the roots. -/
  prod : r * s = 1
  /-- Smoothness excludes a repeated root. -/
  distinct : r ≠ s

theorem Split.root (d : Split A r s) : r ^ 2 + A * r + 1 = 0 := by
  linear_combination r * d.sum - d.prod

theorem Split.swap (d : Split A r s) : Split A s r :=
  ⟨by rw [add_comm, d.sum], by rw [mul_comm, d.prod], d.distinct.symm⟩

theorem Split.separate (d : Split A r s) (ns : ¬ IsSquare x) (ok : IsSquare (rhs A x)) :
    x ≠ -x - A := by
  intro e
  have h : x ^ 2 + A * x + 1 = -((r - s) / 2) ^ 2 := by
    have := odd p
    field_simp
    linear_combination (2 * x + A) * e + (r + s - A) * d.sum - 4 * d.prod
  have sq : IsSquare (x ^ 2 + A * x + 1) := by
    rw [h]
    simpa using neg_one.mul (IsSquare.sq ((r - s) / 2))
  have nz : x ^ 2 + A * x + 1 ≠ 0 := by
    rw [h]
    exact neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr d.distinct) (odd p)))
  apply ns
  have e' := ok.div sq
  rwa [rhs, mul_div_cancel_right₀ _ nz] at e'

variable {P Q : Points A}

theorem nonzero_of_nonsquare (h : ¬ IsSquare x) : x ≠ 0 := by
  rintro rfl
  exact h (by simp)

theorem not_double (h : ¬ IsSquare (X P)) : ¬ ∃ R, (2 : Nat) • R = P := by
  rintro ⟨R, rfl⟩
  have fin : (2 : Nat) • R ≠ 0 := fun e => nonzero_of_nonsquare h (by rw [e]; rfl)
  apply h
  simpa only [sub_zero] using double_square (r := 0) fin (by simp [rhs])

theorem partner_nonzero (ns : ¬ IsSquare x) (ok : IsSquare (rhs A x)) :
    -x - A ≠ 0 := by
  intro e
  have a := (sub_eq_zero.mp e).symm
  rw [a, rhs, neg_mul, ← pow_two, add_neg_cancel] at ok
  exact ns (by simpa using ok)

theorem partner_nonsquare {c : K p} (hc : -x - A = c ^ 2 * x)
    (ns : ¬ IsSquare x) (ok : IsSquare (rhs A x)) : ¬ IsSquare (-x - A) := by
  intro sq
  have nz := partner_nonzero ns ok
  rw [hc] at nz sq
  apply ns
  have e := sq.div (IsSquare.sq c)
  rwa [mul_div_cancel_left₀ _ (left_ne_zero_of_mul nz)] at e

private theorem plus_formula (h : (curve A).Nonsingular x y) (k : (curve A).Nonsingular u v)
    (sum : x + u = -A) (ne : x ≠ u) :
    X (Point.some _ _ h + Point.some _ _ k) = ((y - v) / (x - u)) ^ 2 := by
  rw [x_add h k ne]
  linear_combination -sum

theorem square_sum (h : (curve A).Nonsingular x y) (k : (curve A).Nonsingular u v)
    (sum : x + u = -A) (ne : x ≠ u) :
    IsSquare (X (Point.some _ _ h + Point.some _ _ k)) :=
  (isSquare_iff_exists_sq _).mpr ⟨_, plus_formula h k sum ne⟩

private theorem secant (h : (curve A).Nonsingular x y) (k : (curve A).Nonsingular u v)
    (ne : x ≠ u) (hr : rhs A r = 0) :
    (x - r) * (u - r) * (X (Point.some _ _ h + Point.some _ _ k) - r) =
      ((y * (u - r) - v * (x - r)) / (x - u)) ^ 2 := by
  have a := equation.mp h.1
  have b := equation.mp k.1
  have hd := sub_ne_zero.mpr ne
  rw [x_add h k ne]
  field_simp
  rw [rhs] at hr a b
  linear_combination (u - r) * (x - u) * a + (x - r) * (u - x) * b - (x - u) ^ 2 * hr

private theorem product_ns (h : (curve A).Nonsingular x y) (hy : y ≠ 0)
    (d : Split A r s) (sum : x + u = -A) (ns : ¬ IsSquare x) :
    ¬ IsSquare ((x - r) * (u - r)) := by
  have a := equation.mp h.1
  have e : x * ((x - r) * (u - r)) = -(y ^ 2) := by
    rw [a, rhs]
    linear_combination x * (x - r) * sum + x * r * d.sum - x * d.prod
  have sq : IsSquare (x * ((x - r) * (u - r))) := by
    rw [e]
    simpa using neg_one.mul (IsSquare.sq y)
  intro hs
  have ne : (x - r) * (u - r) ≠ 0 :=
    right_ne_zero_of_mul (e.symm ▸ neg_ne_zero.mpr (pow_ne_zero 2 hy))
  have f := sq.div hs
  apply ns
  rwa [mul_div_cancel_right₀ _ ne] at f

private theorem contradiction_at (h : (curve A).Nonsingular x y)
    (k : (curve A).Nonsingular u v) (hy : y ≠ 0) (d : Split A r s)
    (sum : x + u = -A) (ne : x ≠ u) (ns : ¬ IsSquare x)
    (dbl : ∃ R, (2 : Nat) • R = Point.some _ _ h + Point.some _ _ k) :
    X (Point.some _ _ h + Point.some _ _ k) = r := by
  have hr : rhs A r = 0 := by rw [rhs, d.root, mul_zero]
  obtain ⟨R, eq⟩ := dbl
  have fin : (2 : Nat) • R ≠ 0 := by
    rw [eq, Point.add_of_X_ne ne]
    exact Point.some_ne_zero _
  have sq := double_square fin hr
  rw [eq] at sq
  by_contra e
  have hs : IsSquare ((x - r) * (u - r) * (X (Point.some _ _ h + Point.some _ _ k) - r)) :=
    (isSquare_iff_exists_sq _).mpr ⟨_, secant h k ne hr⟩
  have f := hs.div sq
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr e)] at f
  exact product_ns h hy d sum ns f

/-- The third nonzero coset of the doubling subgroup. -/
theorem sum_not_double (h : (curve A).Nonsingular x y)
    (k : (curve A).Nonsingular u v) (hy : y ≠ 0) (d : Split A r s)
    (sum : x + u = -A) (ne : x ≠ u) (ns : ¬ IsSquare x) :
    ¬ ∃ R, (2 : Nat) • R = Point.some _ _ h + Point.some _ _ k := by
  intro dbl
  exact d.distinct ((contradiction_at h k hy d sum ne ns dbl).symm.trans
    (contradiction_at h k hy d.swap sum ne ns dbl))

/-- Square x-coordinates are preserved by addition, including exceptional fibres. -/
theorem square_add (hp : IsSquare (X P)) (hq : IsSquare (X Q)) :
    IsSquare (X (P + Q)) := by
  by_cases e : P + Q = 0
  · rw [e]; exact IsSquare.zero
  cases P with
  | zero => change IsSquare (X (0 + Q)); rwa [zero_add]
  | some x y h =>
    cases Q with
    | zero => change IsSquare (X (_ + (0 : Points A))); rwa [add_zero]
    | some u v k =>
      by_cases ne : x = u
      · rcases Point.X_eq_iff (h₁ := h) (h₂ := k) |>.mp ne with g | g
        · rw [g, ← two_smul ℕ] at e ⊢
          simpa only [sub_zero] using double_square (r := 0) e (by simp [rhs])
        · exact False.elim (e (by rw [g, neg_add_cancel]))
      by_cases hx : x = 0
      · have hy : y = 0 := by
          have := equation.mp h.1
          simpa [hx, rhs] using this
        have hu : u ≠ 0 := by rw [hx] at ne; exact Ne.symm ne
        have eq := equation.mp k.1
        rw [x_add h k ne, hx, hy, div_pow, zero_sub, zero_sub, neg_sq, neg_sq, eq]
        convert! hq.inv using 1
        change _ = u⁻¹
        unfold rhs
        field_simp
        ring
      by_cases hu : u = 0
      · have hv : v = 0 := by
          have := equation.mp k.1
          simpa [hu, rhs] using this
        have eq := equation.mp h.1
        rw [x_add h k ne, hu, hv, div_pow, sub_zero, sub_zero, eq]
        convert! hp.inv using 1
        change _ = x⁻¹
        unfold rhs
        field_simp
        ring
      have eq := secant (r := 0) h k ne (by simp [rhs])
      simp only [sub_zero] at eq
      have a := (isSquare_iff_exists_sq _).mpr ⟨_, eq⟩
      have sq := a.div (show IsSquare (x * u) from hp.mul hq)
      rwa [mul_div_cancel_left₀ _ (mul_ne_zero hx hu)] at sq

theorem square_smul (n : Nat) (hp : IsSquare (X P)) : IsSquare (X (n • P)) := by
  induction n with
  | zero => rw [zero_nsmul]; exact IsSquare.zero
  | succ n ih => rw [succ_nsmul]; exact square_add ih hp

end SQIsign.Hints
