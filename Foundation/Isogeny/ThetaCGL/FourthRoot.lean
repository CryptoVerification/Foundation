module

public import Foundation.Isogeny.ThetaCGL.Legendre
import Mathlib.Tactic.FieldSimp

/-!
# Degree-four radical step of Theta-CGL

Algorithm 5 takes one fourth root. Two independent bits select one of
its four branches. Comparisons of projective points explicitly retain
the relative nonzero scalar.
-/

@[expose] public section

namespace ThetaCGL.Quartic

variable {F : Type} [Field F]

/-- The first bit controls negation, and the second multiplication by ζ₄. -/
abbrev Block := Bool × Bool

/-- Select the prescribed branch of a fourth root. -/
def branch (i r : F) (b : Block) : F :=
  let x := if b.1 then -r else r
  if b.2 then i * x else x

/-- Algorithm 5 with homogeneous input and homogeneous output. -/
def step (root : F → F) (i : F) (t : Point F) (b : Block) : Point F :=
  let r := branch i (root (radicand t)) b
  (t.1 + r, t.1 - r)

/-- One block per degree-four step. -/
def run (root : F → F) (i : F) (t : Point F) (m : List Block) : Point F :=
  m.foldl (step root i) t

/-- Normalize only at the end, as in Algorithm 8. -/
def hash (root : F → F) (i : F) (t : Point F) (m : List Block) : F :=
  normalize (run root i t m)

/-- Square a selected fourth root to obtain a deterministic square root. -/
def square (root : F → F) (x : F) : F := root x ^ 2

/-- Explicit homogeneous scaling. -/
def scale (c : F) (t : Point F) : Point F := (c * t.1, c * t.2)

theorem plus_scale (c : F) (t : Point F) : plus (scale c t) = c ^ 2 * plus t := by
  simp only [scale, plus]
  ring

theorem minus_scale (c : F) (t : Point F) : minus (scale c t) = c ^ 2 * minus t := by
  simp only [scale, minus]
  ring

theorem rad_scale (c : F) (t : Point F) :
    radicand (scale c t) = c ^ 4 * radicand t := by
  rw [radicand, plus_scale, minus_scale, radicand]
  ring

theorem normalize_scale {c : F} (hc : c ≠ 0) (t : Point F) :
    normalize (scale c t) = normalize t := mul_div_mul_left _ _ hc

theorem regular_scale {c : F} (hc : c ≠ 0) (t : Point F) :
    Regular (scale c t) ↔ Regular t := by
  rw [Regular, plus_scale, minus_scale, Regular]
  simp [scale, hc]

theorem lambda_scale {c : F} (hc : c ≠ 0) (t : Point F) :
    lambda (scale c t) = lambda t := by
  rw [lambda, plus_scale, lambda]
  simp only [scale]
  rw [show 2 * (c * t.1) * (c * t.2) = c ^ 2 * (2 * t.1 * t.2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hc)]

variable {i r : F}

theorem branch_power (hi : i ^ 2 = -1) (r : F) (b : Block) :
    branch i r b ^ 4 = r ^ 4 := by
  have h : i ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hi]; ring
  have neg (z : F) : (-z) ^ 4 = z ^ 4 := by ring
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [branch, mul_pow, h, neg]

private theorem opposite (odd : (2 : F) ≠ 0) {x : F} (hx : x ≠ 0) : -x ≠ x := by
  intro e
  exact mul_ne_zero odd hx (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e)

theorem branch_injective (odd : (2 : F) ≠ 0) (hi : i ^ 2 = -1) (hr : r ≠ 0) :
    Function.Injective (branch i r) := by
  have h (b : Block) : branch i r b ^ 2 = if b.2 then -(r ^ 2) else r ^ 2 := by
    rcases b with ⟨_ | _, _ | _⟩ <;> simp [branch, mul_pow, hi]
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  have same := congrArg (fun x => x ^ 2) e
  rw [h, h] at same
  have bd : b = d := by
    cases b <;> cases d
    · rfl
    · exact False.elim (opposite odd (pow_ne_zero _ hr) same.symm)
    · exact False.elim (opposite odd (pow_ne_zero _ hr) same)
    · rfl
  subst d
  have hin : i ≠ 0 := by intro e; simp [e] at hi
  have ac : (if a then -r else r) = if c then -r else r := by
    cases b
    · exact e
    · exact mul_left_cancel₀ hin e
  cases a <;> cases c
  · rfl
  · exact False.elim (opposite odd hr ac.symm)
  · exact False.elim (opposite odd hr ac)
  · rfl

variable [Fintype F] [DecidableEq F] {root : F → F} {c s : F} {t : Point F}

/-- Arithmetic assumptions at eligible theta null points for degree four. -/
structure Parameters (root : F → F) (i : F) : Prop where
  /-- Odd characteristic. -/
  odd : ringChar F ≠ 2
  /-- Quadratic field. -/
  quadratic : Fintype.card F = ringChar F ^ 2
  /-- Primitive fourth root of unity. -/
  imag : i ^ 2 = -1
  /-- Only the radicands of valid inputs are queried. -/
  fourth : ∀ {t : Point F} {s : F}, State t s → root (radicand t) ^ 4 = radicand t

theorem Parameters.binary (Q : Parameters root i) : ThetaCGL.Parameters (square root) := by
  refine ⟨Q.odd, Q.quadratic, ?_⟩
  intro t s ok
  rw [square, ← pow_mul]
  exact Q.fourth ok

theorem state_scale (hc : c ≠ 0) : State (scale c t) s ↔ State t s := by
  rw [State, regular_scale hc, lambda_scale hc, State]

theorem Parameters.step_injective (Q : Parameters root i) (ok : State t s) :
    Function.Injective (step root i t) := by
  have hr : root (radicand t) ≠ 0 := by
    intro e
    exact ok.1.rad (by rw [← Q.fourth ok, e, zero_pow (by decide : 4 ≠ 0)])
  intro b d e
  exact branch_injective Q.binary.nonzero Q.imag hr (add_left_cancel (congrArg Prod.fst e))

end ThetaCGL.Quartic
