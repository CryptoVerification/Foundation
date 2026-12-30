module

public import Foundation.Isogeny.ThetaCGL.Point
public import Foundation.Isogeny.CGL.Security
import Mathlib.Tactic.FieldSimp

/-!
# Legendre coordinates of the theta walk

In the equation y² = x(x-s)(x-sλ), x = 0 marks the incoming dual.
One always takes the quotient by x = s. The next choice bit is
encoded in the theta coordinates carried to subsequent steps.
-/

@[expose] public section

namespace ThetaCGL

open CGL (Curve Valid)

variable {F : Type} [Field F]

/-- A scaled Legendre model with nonzero roots s and sλ. -/
def legendre (s u : F) : Curve F := ⟨-s * (1 + u), s ^ 2 * u⟩

/-- One ordinary quotient by a nonzero root in the current equation. -/
def move (E : Curve F) (r : F) : Curve F := (E.mark r).quotient

theorem legendre_roots (s u : F) : (legendre s u).Roots s (s * u) := by
  constructor <;> simp only [legendre] <;> ring

theorem legendre_regular {s u : F} (hs : s ≠ 0) (hu : u ≠ 0) (hu' : u ≠ 1) :
    (legendre s u).Regular := by
  refine ⟨mul_ne_zero (pow_ne_zero _ hs) hu, ?_⟩
  have e : (legendre s u).disc = s ^ 2 * (u - 1) ^ 2 := by
    simp only [Curve.disc, legendre]
    ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (sub_ne_zero.mpr hu'))

theorem move_formula (s u : F) :
    move (legendre s u) s = ⟨-2 * s * (2 - u), s ^ 2 * u ^ 2⟩ := by
  simp only [move, Curve.mark, Curve.quotient, Curve.disc, legendre]
  congr 1 <;> ring

theorem scale_digest {s : F} (hs : s ≠ 0) (u : F) :
    (move (legendre s u) s).digest = (move (legendre 1 u) 1).digest := by
  have e : move (legendre s u) s = ⟨s * (move (legendre 1 u) 1).a,
      s ^ 2 * (move (legendre 1 u) 1).b⟩ := by
    rw [move_formula, move_formula]
    congr 1 <;> ring
  rw [e, Curve.digest, Curve.scale _ _ hs]
  rfl

variable {t : Point F} {sqrt : F → F}

theorem Regular.quotient (h : Regular t) (s : F) :
    move (legendre s (lambda t)) s =
      legendre (s * factor t) (normalize t ^ 4) := by
  have := h.1
  have := h.2.2.1
  rw [move_formula, legendre, lambda, normalize, factor]
  congr 1 <;> field_simp
  unfold plus
  ring

variable [Fintype F] [DecidableEq F]

/-- A scaled Legendre representative in the supersingular component. -/
def State (t : Point F) (s : F) : Prop :=
  Regular t ∧ s ≠ 0 ∧ Valid (legendre s (lambda t))

/-- Only the radicands at eligible theta points need a square-root algorithm.
No restriction on the presence of the exceptional j-invariants is made. -/
structure Parameters (sqrt : F → F) : Prop where
  /-- Base field has odd characteristic. -/
  odd : ringChar F ≠ 2
  /-- The field has degree two over the prime field. -/
  quadratic : Fintype.card F = ringChar F ^ 2
  /-- The selected square root is correct at any eligible point. -/
  square : ∀ {t : Point F} {s : F}, State t s → sqrt (radicand t) ^ 2 = radicand t

theorem valid_move (odd : ringChar F ≠ 2) {E : Curve F} (v : Valid E) {r : F}
    (hr : r ^ 2 + E.a * r + E.b = 0) : Valid (move E r) := by
  have k := CGL.Curve.roots (E := E) hr
  have h : Valid (E.mark r) :=
    ⟨k.regular v.1, by rw [E.mark_trace odd k]; exact v.2⟩
  exact h.quotient odd

namespace Parameters

variable (P : Parameters sqrt) {s : F}
include P

theorem nonzero : (2 : F) ≠ 0 := Ring.two_ne_zero P.odd

theorem quotient (ok : State t s) (b : Bool) :
    move (legendre s (lambda t)) s =
      legendre (s * factor t) (lambda (step sqrt t b)) := by
  rw [ok.1.next_lambda P.nonzero (P.square ok) b]
  exact ok.1.quotient s

theorem next (ok : State t s) (b : Bool) : State (step sqrt t b) (s * factor t) := by
  refine ⟨ok.1.next P.nonzero (P.square ok) b, mul_ne_zero ok.2.1 (ok.1.scale P.nonzero), ?_⟩
  rw [← P.quotient ok b]
  exact valid_move P.odd ok.2.2 (legendre_roots _ _).value

theorem run_valid (ok : State t s) (m : List Bool) : ∃ r, State (run sqrt t m) r := by
  induction m generalizing s t with
  | nil => exact ⟨s, ok⟩
  | cons b bs ih => exact ih (P.next ok b)

/-- All final normalizations are defined. -/
theorem denominator (ok : State t s) (m : List Bool) : (run sqrt t m).1 ≠ 0 := by
  obtain ⟨_, h⟩ := P.run_valid ok m
  exact h.1.1

end Parameters
end ThetaCGL
