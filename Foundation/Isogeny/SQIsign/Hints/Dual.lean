module

public import Foundation.Isogeny.SQIsign.Hints.Descent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The marked terminal point

The dual of the quotient with kernel (0, 0) gives an elementary
test for the image of a point with square x-coordinate. We only need
the relation on x-coordinates and its compatibility with doubling.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus WeierstrassCurve WeierstrassCurve.Affine

variable {p : Nat} [Modulus p] {A x y u v : K p}

/-- Coefficients after quotient by the point (0, 0). -/
def dual (A : K p) : CGL.Curve (K p) := ⟨-2 * A, A ^ 2 - 4⟩

/-- Affine group on the other side of the degree-two edge. -/
abbrev Other (A : K p) := (dual A).model.toAffine.Point

/-- Affine abscissa for the quotient curve. -/
def otherX : Other A → K p
  | .zero => 0
  | .some x _ _ => x

namespace Dual

theorem equation_iff :
    (dual A).model.toAffine.Equation u v ↔ v ^ 2 = u * (u ^ 2 - 2 * A * u + (A ^ 2 - 4)) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [dual, CGL.Curve.model, toAffine, zero_mul, add_zero]
  ring_nf

theorem nonsingular (reg : A ^ 2 ≠ 4)
    (h : v ^ 2 = u * (u ^ 2 - 2 * A * u + (A ^ 2 - 4))) :
    (dual A).model.toAffine.Nonsingular u v := by
  let E : CGL.Curve (K p) := ⟨A, 1⟩
  have he : E.Regular :=
    ⟨one_ne_zero, by simpa [CGL.Curve.disc, E] using sub_ne_zero.mpr reg⟩
  have d : dual A = E.quotient := by simp [dual, E, CGL.Curve.quotient, CGL.Curve.disc]
  have inst : (dual A).model.IsElliptic := (dual A).elliptic (odd p)
    (by rw [d]; exact E.quotient_regular (odd p) he)
  exact equation_iff_nonsingular.mp (equation_iff.mpr h)

private theorem double (h : (dual A).model.toAffine.Nonsingular u v) (hv : v ≠ 0) :
    (2 : Nat) • Point.some _ _ h ≠ 0 ∧
    otherX ((2 : Nat) • Point.some _ _ h) = (u ^ 2 - (A ^ 2 - 4)) ^ 2 / (4 * v ^ 2) := by
  have n : (dual A).model.toAffine.negY u v = -v := by
    simp [dual, CGL.Curve.model, WeierstrassCurve.Affine.negY, toAffine]
  have hn : v ≠ (dual A).model.toAffine.negY u v := by
    rw [n]
    intro eq
    exact mul_ne_zero (odd p) hv (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp eq)
  rw [two_smul, Point.add_self_of_Y_ne hn]
  refine ⟨Point.some_ne_zero _, ?_⟩
  rw [otherX, addX, slope_of_Y_ne rfl hn, n]
  have eq := equation_iff.mp h.1
  have := odd p
  simp only [dual, CGL.Curve.model, toAffine, zero_mul, add_zero]
  rw [sub_neg_eq_add, ← two_mul]
  simp only [show (4 : K p) = 2 ^ 2 by ring]
  field_simp
  linear_combination (8 * A - 8 * u) * eq

/-- The normalized dual abscissa relation, cleared of denominators. -/
def Lift (P : Points A) (U : Other A) : Prop :=
  U ≠ 0 ∧ otherX U ≠ 0 ∧
    otherX U ^ 2 - 2 * A * otherX U + (A ^ 2 - 4) = 4 * X P * otherX U

variable {P : Points A} {U : Other A}

theorem lift (reg : A ^ 2 ≠ 4) (fin : P ≠ 0) (sq : IsSquare (X P)) :
    ∃ U, Lift P U := by
  cases P with
  | zero => contradiction
  | some x y h =>
    obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp sq
    change x = z ^ 2 at hz
    obtain ⟨w, hw⟩ : ∃ w, w ^ 2 = x ^ 2 + A * x + 1 := by
      by_cases hx : x = 0
      · exact ⟨1, by simp [hx]⟩
      refine ⟨y / z, ?_⟩
      rw [div_pow, ← hz, equation.mp h.1, rhs, mul_div_cancel_left₀ _ hx]
    let u := A + 2 * x + 2 * w
    have e : u ^ 2 - 2 * A * u + (A ^ 2 - 4) = 4 * x * u := by
      unfold u
      linear_combination 4 * hw
    have ne : u ≠ 0 := by
      intro f
      apply reg
      simpa [f, sub_eq_zero] using e
    have eq : (2 * z * u) ^ 2 = u * (u ^ 2 - 2 * A * u + (A ^ 2 - 4)) := by
      rw [e, hz]
      ring
    refine ⟨.some _ _ (nonsingular reg eq), Point.some_ne_zero _, ne, e⟩

private theorem lifted_x (hx : x ≠ 0) (hv : v ≠ 0)
    (eq : u ^ 2 - 2 * A * u + (A ^ 2 - 4) = 4 * x * u) (ev : v ^ 2 = 4 * x * u ^ 2) :
    (u ^ 2 - (A ^ 2 - 4)) ^ 2 / (4 * v ^ 2) = (x ^ 2 + A * x + 1) / x := by
  have h4 : (4 : K p) ≠ 0 := by rw [show (4 : K p) = 2 ^ 2 by ring]; exact pow_ne_zero _ (odd p)
  rw [div_eq_div_iff (mul_ne_zero h4 (pow_ne_zero _ hv)) hx, ev]
  linear_combination x * (u ^ 2 + 2 * A * u + (A ^ 2 - 4) + 4 * x * u) * eq

theorem next (h : Lift P U) (fin : (2 : Nat) • P ≠ 0) :
    Lift ((2 : Nat) • P) ((2 : Nat) • U) := by
  obtain ⟨hu, nz, rel⟩ := h
  cases P with
  | zero => exact False.elim (fin (by rw [two_smul]; exact zero_add _))
  | some x y hp =>
    cases U with
    | zero => contradiction
    | some u v hq =>
      change u ≠ 0 at nz
      change u ^ 2 - 2 * A * u + (A ^ 2 - 4) = 4 * x * u at rel
      have hy : y ≠ 0 := mt (two_y hp).mpr fin
      have er := equation.mp hp.1
      have rhs_ne : rhs A x ≠ 0 := er ▸ pow_ne_zero 2 hy
      have hx := left_ne_zero_of_mul rhs_ne
      have hf : x ^ 2 + A * x + 1 ≠ 0 := right_ne_zero_of_mul rhs_ne
      have ev : v ^ 2 = 4 * x * u ^ 2 := by rw [equation_iff.mp hq.1, rel]; ring
      have hv : v ≠ 0 := by
        intro e
        rw [e, zero_pow (by decide : 2 ≠ 0), show (4 : K p) = 2 ^ 2 by ring] at ev
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (odd p)) hx) (pow_ne_zero _ nz) ev.symm
      obtain ⟨f, d⟩ := double hq hv
      rw [lifted_x hx hv rel ev] at d
      have := odd p
      rw [Lift, d, double_eq hp hy]
      refine ⟨f, div_ne_zero hf hx, ?_⟩
      unfold rhs
      simp only [show (4 : K p) = 2 ^ 2 by ring]
      have aux (z : K p) (hz : z ≠ 0) : 2 ^ 2 * ((x ^ 2 - 1) ^ 2 / (2 ^ 2 * (x * z))) *
          (z / x) = (x ^ 2 - 1) ^ 2 / x ^ 2 := by field_simp
      rw [aux _ hf]
      field_simp
      ring

theorem iterate (h : Lift P U) (k : Nat) (fin : (2 ^ k : Nat) • P ≠ 0) :
    Lift ((2 ^ k : Nat) • P) ((2 ^ k : Nat) • U) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_smul] at fin
    have g : (2 ^ k : Nat) • P ≠ 0 := by
      intro e
      apply fin
      rw [e, two_smul, add_zero]
    rw [pow_succ', mul_smul, mul_smul]
    exact next (ih g) fin

theorem terminal (h : Lift P U) (kill : (2 : Nat) • U = 0) : X P = 0 := by
  obtain ⟨hu, nz, rel⟩ := h
  cases U with
  | zero => contradiction
  | some u v hv =>
    change u ≠ 0 at nz
    change u ^ 2 - 2 * A * u + (A ^ 2 - 4) = 4 * X P * u at rel
    have zero : v = 0 := by
      by_contra e
      exact (double hv e).1 kill
    have eq := equation_iff.mp hv.1
    rw [zero, zero_pow (by decide : 2 ≠ 0), rel] at eq
    have h4 : (4 : K p) ≠ 0 := by rw [show (4 : K p) = 2 ^ 2 by ring]; exact pow_ne_zero _ (odd p)
    by_contra e
    exact mul_ne_zero nz (mul_ne_zero (mul_ne_zero h4 e) nz) eq.symm

private theorem zero_x {V : Other A} (e : otherX V = 0) : (2 : Nat) • V = 0 := by
  cases V with
  | zero => rw [two_smul]; exact zero_add _
  | some u v h =>
    change u = 0 at e
    have eq := equation_iff.mp h.1
    rw [e, zero_mul, sq_eq_zero_iff] at eq
    rw [two_smul, Point.add_self_of_Y_eq]
    simp [eq, dual, CGL.Curve.model, WeierstrassCurve.Affine.negY, toAffine]

private theorem terminal_odd {c : Nat} (h : Lift P U) (hc : Odd c)
    (fin : P ≠ 0) (hp : (2 : Nat) • P = 0) (kill : c • (2 : Nat) • U = 0) :
    X P = 0 := by
  by_contra hx
  have hu : (2 : Nat) • U ≠ 0 := fun eq => hx (terminal h eq)
  have hz : otherX ((2 : Nat) • U) = 0 := by
    obtain ⟨f, nz, rel⟩ := h
    cases P with
    | zero => contradiction
    | some x y r =>
      change x ≠ 0 at hx
      have eq := equation.mp r.1
      rw [(two_y r).mp hp, zero_pow (by decide : 2 ≠ 0), rhs] at eq
      have he := (mul_eq_zero.mp eq.symm).resolve_left hx
      cases U with
      | zero => contradiction
      | some u v t =>
        have hv : v ≠ 0 := by
          intro z
          apply hu
          rw [two_smul, Point.add_self_of_Y_eq]
          simp [z, dual, CGL.Curve.model, WeierstrassCurve.Affine.negY, toAffine]
        have ev : v ^ 2 = 4 * x * u ^ 2 := by
          change u ^ 2 - 2 * A * u + (A ^ 2 - 4) = 4 * x * u at rel
          rw [equation_iff.mp t.1, rel]
          ring
        rw [(double t hv).2, lifted_x (u := u) hx hv rel ev, he, zero_div]
  obtain ⟨a, ha⟩ := hc
  rw [ha, add_smul, mul_comm 2 a, mul_smul, zero_x hz, one_smul, nsmul_zero, zero_add] at kill
  exact hu kill

/-- Exponent bound on the quotient rational group suffices to identify
the top point. The odd part of the cofactor is applied on the source. -/
theorem marked_top (reg : A ^ 2 ≠ 4) {c f : Nat}
    (kill : ∀ U : Other A, (2 ^ (f + 1) * c : Nat) • U = 0)
    (odd : Odd c) (sq : IsSquare (X P)) (fin : (2 ^ f * c : Nat) • P ≠ 0)
    (torsion : (2 ^ (f + 1) * c : Nat) • P = 0) :
    (2 ^ f * c : Nat) • P = marked reg := by
  rw [mul_smul] at fin torsion ⊢
  have hc : c • P ≠ 0 := by
    intro e
    exact fin (by rw [e]; simp)
  obtain ⟨U, h⟩ := lift reg hc (square_smul c sq)
  rw [pow_succ', mul_smul] at torsion
  refine x_zero reg fin (terminal_odd (iterate h f fin) odd fin torsion ?_)
  rw [← mul_smul, ← mul_smul, Nat.mul_assoc, Nat.mul_comm c, ← pow_succ']
  exact kill U

end Dual
end SQIsign.Hints
