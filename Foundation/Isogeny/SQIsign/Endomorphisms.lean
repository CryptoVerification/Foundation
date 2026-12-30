module

public import Foundation.Isogeny.SQIsign.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Explicit maps on the geometric starting curve

All points below belong to mathlib's nonsingular affine point group
with infinity. Both endomorphisms preserve secants, tangents and the
vertical-line branch of addition.
-/

@[expose] public section

namespace SQIsign.Start

open WeierstrassCurve WeierstrassCurve.Affine Isogeny
noncomputable section

variable {F : Type} [Field F] [DecidableEq F]

def curve (F : Type) [Field F] : Affine F := ⟨0,0,0,1,0⟩

abbrev Points (F : Type) [Field F] := (curve F).Point

omit [DecidableEq F] in
theorem elliptic (odd : (2 : F) ≠ 0) : (curve F).IsElliptic := by
  have four : (4 : F) ≠ 0 := by rw [show (4 : F) = 2^2 by ring]; exact pow_ne_zero _ odd
  exact CGL.Curve.elliptic (⟨0,1⟩ : CGL.Curve F) odd ⟨one_ne_zero, by
    simp [CGL.Curve.disc, four]⟩

omit [DecidableEq F] in
theorem equation {x y : F} :
    (curve F).Equation x y ↔ y^2 = x^3 + x := by
  rw [equation_iff]
  simp [curve]

structure Transform (F : Type) [Field F] where
  σ : F →+* F
  a : F
  b : F
  aa : a^2 = 1
  bb : b^2 = a
  odd : (2 : F) ≠ 0

namespace Transform

variable (T : Transform F)

omit [DecidableEq F] in
theorem an : T.a ≠ 0 := by
  intro e
  have h := T.aa
  simp [e] at h

omit [DecidableEq F] in
theorem bn : T.b ≠ 0 := by
  intro e
  apply T.an
  rw [← T.bb, e, zero_pow (by decide : 2 ≠ 0)]

omit [DecidableEq F] in
theorem on_curve {x y : F} (h : (curve F).Nonsingular x y) :
    (curve F).Nonsingular (T.a * T.σ x) (T.b * T.σ y) := by
  have := elliptic T.odd
  apply equation_iff_nonsingular.mp
  rw [equation, mul_pow, T.bb, ← map_pow, equation.mp h.1, map_add, map_pow, mul_pow,
    pow_succ T.a 2, T.aa, one_mul, mul_add]

def point : Points F → Points F
  | .zero => 0
  | .some _ _ h => .some _ _ (T.on_curve h)

omit [DecidableEq F] in
private theorem vertical (x y u v : F) :
    (T.a*T.σ x = T.a*T.σ u ∧ T.b*T.σ y = (curve F).negY (T.a*T.σ u) (T.b*T.σ v)) ↔
    (x = u ∧ y = (curve F).negY u v) := by
  simp only [curve, negY, zero_mul, sub_zero, ← mul_neg, ← map_neg,
    mul_right_inj' T.an, mul_right_inj' T.bn, T.σ.injective.eq_iff]

private theorem slopes {x y u v : F} (ne : ¬(x = u ∧ y = (curve F).negY u v)) :
    (curve F).slope (T.a*T.σ x) (T.a*T.σ u) (T.b*T.σ y) (T.b*T.σ v) =
    T.a*T.b * T.σ ((curve F).slope x u y v) := by
  have inv : T.a⁻¹ = T.a := inv_eq_of_mul_eq_one_right (by rw [← pow_two, T.aa])
  have inv' : T.b⁻¹ = T.a*T.b :=
    inv_eq_of_mul_eq_one_right (by rw [mul_left_comm, ← pow_two, T.bb, ← pow_two, T.aa])
  by_cases e : x = u
  · have nv := mt (T.vertical x y u v).mp ne
    have ex := congrArg (fun z => T.a*T.σ z) e
    rw [slope_of_Y_ne ex (fun h => nv ⟨ex,h⟩), slope_of_Y_ne e (fun h => ne ⟨e,h⟩)]
    rw [map_div₀, map_sub]
    simp only [curve, negY, zero_mul, mul_zero, sub_zero, add_zero, mul_pow, T.aa,
      one_mul, ← mul_neg, ← mul_sub, map_add, map_mul, map_ofNat,
      map_zero, map_sub, map_neg, map_pow, map_one, div_eq_mul_inv, mul_inv_rev, inv']
    ring
  · have ex : T.a*T.σ x ≠ T.a*T.σ u :=
      fun h => e (T.σ.injective (mul_left_cancel₀ T.an h))
    rw [slope_of_X_ne ex, slope_of_X_ne e, map_div₀, map_sub, map_sub, ← mul_sub, ← mul_sub,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv]
    ring

theorem add (P Q : Points F) : T.point (P+Q) = T.point P + T.point Q := by
  cases P with
  | zero => cases Q <;> rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some u v k =>
      by_cases e : x = u ∧ y = (curve F).negY u v
      · have ⟨a,b⟩ := (T.vertical x y u v).mpr e
        rw [Point.add_of_Y_eq e.1 e.2]
        exact (Point.add_of_Y_eq (h₁ := T.on_curve h) (h₂ := T.on_curve k) a b).symm
      rw [Point.add_some e, point, point, point, Point.add_some (mt (T.vertical x y u v).mp e),
        Point.some.injEq, T.slopes e]
      simp only [addY, negY, negAddY, addX, curve, zero_mul, add_zero, sub_zero, map_sub,
        map_neg, map_add, map_mul, map_pow, mul_pow, T.aa, T.bb, one_mul]
      constructor
      · ring
      · generalize T.σ ((curve F).slope x u y v) = l
        ring_nf
        simp only [T.aa]
        ring

def hom : AddMonoid.End (Points F) := AddMonoidHom.mk' T.point T.add

theorem some {x y : F} (h : (curve F).Nonsingular x y) :
    T.hom (.some x y h) = .some _ _ (T.on_curve h) := rfl

end Transform

variable {p : Nat} [m : Modulus p] [CharP F p] {u : F}

omit [DecidableEq F] in
theorem odd (p : Nat) [hp : Modulus p] [CharP F p] : (2 : F) ≠ 0 := by
  change ((2 : Nat) : F) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff F p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.residue; omega)

open scoped Isogeny.Modulus

/-- The automorphism (x,y) ↦ (-x,uy), u²=-1. -/
def rotation (p : Nat) [Modulus p] [CharP F p] (hu : u^2 = -1) : Transform F :=
  ⟨RingHom.id F, -1, u, by simp, hu, odd p⟩

/-- The p-power Frobenius on the same model. -/
def pi (p : Nat) [Modulus p] [CharP F p] : Transform F :=
  ⟨frobenius F p, 1, 1, by simp, by simp, odd p⟩

omit [DecidableEq F] in
private theorem power (p : Nat) [hp : Modulus p] {x : F} (h : x^2 = -1) :
    x ^ p = -x := by
  have e : x^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, h]; simp
  have k := hp.residue
  rw [show p = 4 * (p/4) + 3 by omega, pow_add, pow_mul, e, one_pow, one_mul,
    pow_succ, h, neg_one_mul]

theorem square (p : Nat) [Modulus p] [CharP F p] (hu : u^2 = -1) :
    (rotation p hu).hom * (rotation p hu).hom = -1 := by
  ext P
  change (rotation p hu).hom ((rotation p hu).hom P) = -P
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Transform.some, Transform.some, Point.neg_some, Point.some.injEq]
    simp [rotation, curve, negY, ← mul_assoc, ← pow_two, hu]

theorem anticommute (p : Nat) [Modulus p] [CharP F p] (hu : u^2 = -1) :
    (rotation p hu).hom * (pi (F := F) p).hom = -((pi p).hom * (rotation p hu).hom) := by
  ext P
  change (rotation p hu).hom ((pi p).hom P) = -((pi p).hom ((rotation p hu).hom P))
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Transform.some, Transform.some, Transform.some, Transform.some,
      Point.neg_some, Point.some.injEq]
    have e : frobenius F p u = -u := power p hu
    simp [rotation, pi, curve, negY, e]

theorem two (p : Nat) [Modulus p] [CharP F p] (hu : u^2 = -1)
    (P : Points F) (kill : (2 : Nat) • P = 0) :
    (rotation p hu).hom P + (pi p).hom P = 0 := by
  cases P with
  | zero => exact zero_add _
  | some x y h =>
    rw [two_smul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at kill
    have hy := kill.2
    simp only [curve, negY, zero_mul, sub_zero] at hy
    rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right (odd p)] at hy
    subst y
    have root : x = 0 ∨ x ^ 2 = -1 := by
      have hx := equation.mp h.1
      rw [zero_pow (by decide : 2 ≠ 0), eq_comm, pow_succ, ← add_one_mul, mul_eq_zero,
        add_eq_zero_iff_eq_neg] at hx
      tauto
    rw [Transform.some, Transform.some]
    apply Point.add_of_Y_eq
    · rcases root with rfl | r
      · simp [rotation, pi]
      · simp [rotation, pi, frobenius_def, power p r]
    · simp [curve, negY]

/-- A single scalar identity on geometric points remains in addition to
surjectivity of doubling. -/
theorem action (hu : u^2 = -1)
    (divide : Function.Surjective fun P : Points F => (2 : Nat) • P)
    (frob : (pi (F := F) p).hom * (pi p).hom = -(p : AddMonoid.End (Points F))) :
    ∃ ρ : Quat.order p →+* AddMonoid.End (Points F),
      ρ (Quat.i p) = (rotation p hu).hom ∧ ρ (Quat.j p) = (pi p).hom :=
  Quat.extend _ _ divide (square p hu) frob (anticommute p hu) (two p hu)

end
end SQIsign.Start
