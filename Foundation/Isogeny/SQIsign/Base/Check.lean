module

public import Foundation.Isogeny.SQIsign.Base.Double

/-!
# Certificates for the three public SQIsign bases

Each certificate checks two affine points, the sign fixed by the difference,
and the last two layers of the repeated doublings of the two abscissae.
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Isogeny.Pair Hints WeierstrassCurve.Affine

/-- Three published coordinates and two witnesses for their common lift. -/
structure Data where
  /-- Abscissa of P. -/
  x : Pair
  /-- Abscissa of Q. -/
  y : Pair
  /-- Abscissa of P − Q. -/
  z : Pair
  /-- Witness for the ordinate of P. -/
  u : Pair
  /-- Witness for the ordinate of Q. -/
  v : Pair

namespace Data

variable (T : Data) (p : Nat)

/-- Curve membership in the base model. -/
def onCurve (x u : Pair) := sqr p u == mul p x (add p (sqr p x) (1, 0))

/-- Only the first point needs a separate final doubling. The second
is required to be precisely the distinguished point after k doublings. -/
def check (k : Nat) : Bool :=
  let a := iterate p T.x k
  let b := iterate p T.y k
  let t := twice p a
  [T.x, T.y, T.z, T.u, T.v].all (canonical p) &&
    onCurve p T.x T.u && onCurve p T.y T.v && nz p (sub p T.x T.y) &&
    (sqr p (add p T.u T.v) == mul p (add p (add p T.z T.x) T.y) (sqr p (sub p T.x T.y))) &&
    nz p a.2 && nz p b.2 && nz p a.1 && (b.1 == (0, 0)) && nz p t.1 && (t.2 == (0, 0))

variable {p} [Modulus p] {k : Nat}

/-- Smoothness certified by the base curve construction. -/
theorem regular (p : Nat) [Modulus p] : (0 : K p) ^ 2 ≠ 4 := (Field.origin p).property.1

theorem on_curve {x u : Pair} (h : onCurve p x u = true) :
    (curve 0).Nonsingular (read p x) (read p u) := by
  apply Hints.nonsingular (regular p)
  have e := congrArg (read p) (beq_iff_eq.mp h)
  simpa [read_sqr, read_mul, read_add, read_nat, rhs] using e

/-- Statements about the actual point group implied by the arithmetic checks. -/
structure Valid (p k : Nat) [Modulus p] : Prop where
  /-- All ten components are reduced. -/
  bounds : ∀ a ∈ [T.x, T.y, T.z, T.u, T.v], a.1 < p ∧ a.2 < p
  /-- First lift. -/
  left : (curve 0).Nonsingular (read p T.x) (read p T.u)
  /-- Second lift. -/
  right : (curve 0).Nonsingular (read p T.y) (read p T.v)
  /-- The signs realize the published difference. -/
  difference : X (Point.some _ _ left - Point.some _ _ right) = read p T.z
  /-- The first point is killed by the full power. -/
  killed : (2 ^ (k + 1) : Nat) • Point.some _ _ left = 0
  /-- The first point survives the previous doubling. -/
  finite : (2 ^ k : Nat) • Point.some _ _ left ≠ 0
  /-- Its abscissa differs from that of the second terminal point. -/
  nonzero : X ((2 ^ k : Nat) • Point.some _ _ left) ≠ 0
  /-- The required orientation in §3.1. -/
  terminal : (2 ^ k : Nat) • Point.some _ _ right = marked (regular p)

theorem valid (h : T.check p k = true) : T.Valid p k := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bs, a⟩, b⟩, ne⟩, diff⟩, l⟩, r⟩, m⟩, n⟩, hi⟩, lo⟩ := h
  have A := on_curve a
  have B := on_curve b
  have ha := represents A k
  have hb := represents B k
  refine ⟨by simpa [canonical] using bs, A, B, ?_, ?_, ha.finite l, ?_, ?_⟩
  · have xy := Pair.nonzero p ne
    rw [read_sub, sub_ne_zero] at xy
    rw [x_sub A B xy, sub_zero, div_pow, eq_comm, eq_sub_iff_add_eq, eq_sub_iff_add_eq,
      eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr xy))]
    have eq := congrArg (read p) diff
    simp only [read_sqr, read_add, read_mul, read_sub] at eq
    rw [eq]
    ring
  · rw [pow_succ', mul_smul]
    exact ha.double.zero hi lo
  · intro z
    have e := ha.coord (ha.finite l)
    rw [z, zero_mul] at e
    exact Pair.nonzero p m e
  · apply x_zero (regular p) (hb.finite r)
    have e := hb.coord (hb.finite r)
    rw [n, read_nat, Nat.cast_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Pair.nonzero p r)

/-- The specified two-power torsion basis. -/
def basis (h : T.check p k = true) : SIDH.Basis (Points (0 : K p)) (2 ^ (k + 1)) :=
  let v := T.valid h
  let P := Point.some _ _ v.left
  let Q := Point.some _ _ v.right
  have q : (2 ^ (k + 1) : Nat) • Q = 0 := by
    rw [pow_succ', mul_smul, v.terminal, marked_order]
  have nq : (2 ^ k : Nat) • Q ≠ 0 := by
    rw [v.terminal]
    simp [marked]
  have d : X ((2 ^ k : Nat) • P) ≠ X ((2 ^ k : Nat) • Q) := by
    rw [v.terminal]
    exact v.nonzero
  ⟨P, Q, v.killed, q, Torsion.independent (.inl rfl) k v.killed q v.finite nq
    (fun e => d (congrArg X e)) (fun e => d ((congrArg X e).trans (X_neg _)))⟩

end Data
end SQIsign.Base
