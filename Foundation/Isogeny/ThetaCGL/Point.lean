module

public import Foundation.Isogeny.CGL.Curve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Theta-CGL in dimension one, degree two

Algorithms 1 and 8 of Kunzweiler et al. The step uses homogeneous
coordinates and one square root. Normalization is deferred until the end.
-/

@[expose] public section

namespace ThetaCGL

variable {F : Type} [Field F]

/-- Level-two theta null coordinates. -/
abbrev Point (F : Type) := F × F

/-- Sum after squaring and applying the Hadamard transform. -/
def plus (t : Point F) : F := t.1 ^ 2 + t.2 ^ 2

/-- Difference after squaring and applying the Hadamard transform. -/
def minus (t : Point F) : F := t.1 ^ 2 - t.2 ^ 2

/-- The open chart on which all coordinates used in the proof are nonzero. -/
def Regular (t : Point F) : Prop :=
  t.1 ≠ 0 ∧ t.2 ≠ 0 ∧ plus t ≠ 0 ∧ minus t ≠ 0

/-- Normalize to (1 : z) and return z. -/
def normalize (t : Point F) : F := t.2 / t.1

/-- Single radicand of Algorithm 1. -/
def radicand (t : Point F) : F := plus t * minus t

/-- Choose the sign before applying the second Hadamard transform. -/
def step (sqrt : F → F) (t : Point F) (b : Bool) : Point F :=
  let y := if b then -sqrt (radicand t) else sqrt (radicand t)
  (plus t + y, plus t - y)

/-- Algorithm 8 at g=1 and k=1. -/
def run (sqrt : F → F) (t : Point F) (m : List Bool) : Point F :=
  m.foldl (step sqrt) t

/-- Normalized hash output. -/
def hash (sqrt : F → F) (t : Point F) (m : List Bool) : F :=
  normalize (run sqrt t m)

/-- Legendre parameter in homogeneous theta coordinates. -/
def lambda (t : Point F) : F := (2 * t.1 * t.2 / plus t) ^ 2

/-- Rescaling between the marked quotient and the next Legendre equation. -/
def factor (t : Point F) : F := (2 * t.1 ^ 2 / plus t) ^ 2

variable {t : Point F} {sqrt : F → F}

theorem Regular.norm (h : Regular t) : normalize t ≠ 0 := div_ne_zero h.2.1 h.1

theorem Regular.rad (h : Regular t) : radicand t ≠ 0 := mul_ne_zero h.2.2.1 h.2.2.2

theorem Regular.fourth (h : Regular t) : normalize t ^ 4 ≠ 1 := by
  intro eq
  have e : plus t * minus t = 0 := by
    rw [normalize, div_pow, div_eq_iff (pow_ne_zero 4 h.1), one_mul] at eq
    rw [plus, minus]
    linear_combination -eq
  exact h.rad e

theorem Regular.scale (h : Regular t) (odd : (2 : F) ≠ 0) : factor t ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (mul_ne_zero odd (pow_ne_zero _ h.1)) h.2.2.1)

theorem Regular.parameter (h : Regular t) (odd : (2 : F) ≠ 0) :
    lambda t ≠ 0 ∧ lambda t ≠ 1 := by
  refine ⟨pow_ne_zero _ (div_ne_zero (mul_ne_zero (mul_ne_zero odd h.1) h.2.1) h.2.2.1), ?_⟩
  intro eq
  rw [lambda, div_pow, div_eq_iff (pow_ne_zero 2 h.2.2.1), one_mul, plus] at eq
  apply pow_ne_zero 2 h.2.2.2
  rw [minus]
  linear_combination -eq

theorem Regular.chart (h : Regular t) :
    lambda t = (2 * normalize t / (1 + normalize t ^ 2)) ^ 2 ∧
      factor t = (2 / (1 + normalize t ^ 2)) ^ 2 := by
  have hd : 1 + normalize t ^ 2 = plus t / t.1 ^ 2 := by
    have := h.1
    rw [normalize, plus]
    field_simp
  rw [hd, lambda, factor, normalize]
  have := h.1
  have := h.2.2.1
  constructor <;> field_simp

private theorem transformed (b : Bool) (hs : sqrt (radicand t) ^ 2 = radicand t) :
    let z := step sqrt t b
    z.1 * z.2 = 2 * plus t * t.2 ^ 2 ∧ plus z = 4 * plus t * t.1 ^ 2 ∧
      minus z = 4 * plus t * (if b then -sqrt (radicand t) else sqrt (radicand t)) := by
  have e : plus t - minus t = 2 * t.2 ^ 2 := by unfold plus minus; ring
  have e' : plus t + minus t = 2 * t.1 ^ 2 := by unfold plus minus; ring
  let y := if b then -sqrt (radicand t) else sqrt (radicand t)
  have hy : y ^ 2 = plus t * minus t := by
    cases b <;> simp [y, hs] <;> rfl
  change (plus t + y) * (plus t - y) = _ ∧
    (plus t + y) ^ 2 + (plus t - y) ^ 2 = _ ∧ (plus t + y) ^ 2 - (plus t - y) ^ 2 = _
  refine ⟨?_, ?_, ?_⟩
  · linear_combination plus t * e - hy
  · linear_combination 2 * plus t * e' + 2 * hy
  · unfold y
    ring

theorem Regular.next (h : Regular t) (odd : (2 : F) ≠ 0)
    (hs : sqrt (radicand t) ^ 2 = radicand t) (b : Bool) : Regular (step sqrt t b) := by
  obtain ⟨hp, hs', hd⟩ := transformed b hs
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero _ odd
  have ne : (step sqrt t b).1 * (step sqrt t b).2 ≠ 0 := hp.symm ▸
    mul_ne_zero (mul_ne_zero odd h.2.2.1) (pow_ne_zero _ h.2.1)
  have hr : sqrt (radicand t) ≠ 0 := by
    intro e
    exact h.rad (by rw [← hs, e, zero_pow (by decide : 2 ≠ 0)])
  refine ⟨left_ne_zero_of_mul ne, right_ne_zero_of_mul ne, ?_, ?_⟩
  · rw [hs']
    exact mul_ne_zero (mul_ne_zero h4 h.2.2.1) (pow_ne_zero _ h.1)
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero h4 h.2.2.1) (by split <;> simp [hr])

/-- The next normalized point determines the previous squared ratio. -/
theorem Regular.back (h : Regular t) (odd : (2 : F) ≠ 0)
    (hs : sqrt (radicand t) ^ 2 = radicand t) (b : Bool) :
    let z := normalize (step sqrt t b)
    2 * z / (1 + z ^ 2) = normalize t ^ 2 := by
  let u := step sqrt t b
  have hu : Regular u := h.next odd hs b
  have hd : 1 + normalize u ^ 2 = plus u / u.1 ^ 2 := by
    have := hu.1
    rw [normalize, plus]
    field_simp
  have e : 2 * normalize u / (1 + normalize u ^ 2) = 2 * (u.1 * u.2) / plus u := by
    have := hu.1
    have := hu.2.2.1
    rw [hd, normalize]
    field_simp
  obtain ⟨hp, hs', _⟩ := transformed b hs
  have := h.1
  have := h.2.2.1
  change 2 * normalize u / (1 + normalize u ^ 2) = normalize t ^ 2
  rw [e, hp, hs', normalize, show (4 : F) = 2 ^ 2 by ring]
  field_simp

/-- The target Legendre curve is independent of this step's sign. -/
theorem Regular.next_lambda (h : Regular t) (odd : (2 : F) ≠ 0)
    (hs : sqrt (radicand t) ^ 2 = radicand t) (b : Bool) :
    lambda (step sqrt t b) = normalize t ^ 4 := by
  rw [((h.next odd hs b).chart).1, h.back odd hs b, ← pow_mul]

/-- The two signs differ in the scaling of the following quotient. -/
theorem Regular.sign (h : Regular t) (odd : (2 : F) ≠ 0)
    (hs : sqrt (radicand t) ^ 2 = radicand t) :
    Function.Injective fun b => factor (step sqrt t b) := by
  let w := step sqrt t false
  have hw : Regular w := h.next odd hs false
  have he : step sqrt t true = (w.2, w.1) := by simp [w, step, sub_eq_add_neg]
  have ne : factor (step sqrt t false) ≠ factor (step sqrt t true) := by
    rw [he]
    change factor w ≠ factor (w.2, w.1)
    have e : plus (w.2, w.1) = plus w := add_comm _ _
    rw [factor, factor, e]
    intro eq
    rw [div_pow, div_pow, div_left_inj' (pow_ne_zero _ hw.2.2.1), mul_pow, mul_pow,
      mul_right_inj' (pow_ne_zero _ odd)] at eq
    apply hw.rad
    rw [radicand, plus, minus]
    change (w.1 ^ 2) ^ 2 = (w.2 ^ 2) ^ 2 at eq
    linear_combination eq
  intro b c eq
  cases b <;> cases c
  · rfl
  · exact False.elim (ne eq)
  · exact False.elim (ne eq.symm)
  · rfl

end ThetaCGL
