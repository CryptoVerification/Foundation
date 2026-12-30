module

public import Foundation.Isogeny.Torsion.Power
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Ring

/-!
# Full two-power torsion on Montgomery curves

Over a field of characteristic different from two, a finite point fixed
by negation has ordinate zero. Its abscissa is zero or one of the two
possible roots of X² + AX + 1. This bounds the doubling kernel, hence the
kernel of every power of two. An independent pair then exhausts it.
-/

@[expose] public section

namespace Isogeny.Torsion

open WeierstrassCurve.Affine

variable {F : Type} [Field F] (A : F)

/-- Montgomery model y² = x³ + A x² + x. -/
def montgomery : WeierstrassCurve F := ⟨0, A, 0, 1, 0⟩

/-- Rational nonsingular points, including the neutral point. -/
abbrev Points := (montgomery A).toAffine.Point

private noncomputable def root := Classical.epsilon (fun x : F => x ^ 2 + A * x + 1 = 0)

private theorem other_root (x : F) (hx : x ^ 2 + A * x + 1 = 0) (h : x ≠ root A) :
    x + root A + A = 0 := by
  have hr : root A ^ 2 + A * root A + 1 = 0 :=
    Classical.epsilon_spec (p := fun z : F => z ^ 2 + A * z + 1 = 0) ⟨x, hx⟩
  have e : (x - root A) * (x + root A + A) = 0 := by
    calc
      _ = (x ^ 2 + A * x + 1) - (root A ^ 2 + A * root A + 1) := by ring
      _ = 0 := by rw [hx, hr, sub_zero]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h)

variable [DecidableEq F]

private theorem affine_two {x y : F} (h : (montgomery A).toAffine.Nonsingular x y)
    (h₂ : (2 : F) ≠ 0) (ht : (2 : ℕ) • Point.some x y h = 0) :
    y = 0 ∧ (x = 0 ∨ x ^ 2 + A * x + 1 = 0) := by
  rw [two_smul] at ht
  have neg := eq_neg_of_add_eq_zero_left ht
  rw [Point.neg_some] at neg
  have hy : y = -y := by
    simpa [negY, WeierstrassCurve.toAffine, montgomery] using (Point.some.inj neg).2
  have yz : y = 0 :=
    (mul_eq_zero.mp (show (2 : F) * y = 0 by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact hy)).resolve_left h₂
  refine ⟨yz, mul_eq_zero.mp ?_⟩
  have e : 0 = x ^ 3 + A * x ^ 2 + x := by
    simpa [equation_iff, WeierstrassCurve.toAffine, montgomery, yz] using h.1
  calc
    _ = x ^ 3 + A * x ^ 2 + x := by ring
    _ = 0 := e.symm

private noncomputable def tag : Points A → Option (Option Bool)
  | .zero => none
  | .some x _ _ => some (if x = 0 then none else some (decide (x = root A)))

private theorem tag_injective (h₂ : (2 : F) ≠ 0) :
    Function.Injective (fun x : Killed (Points A) 2 => tag A x.val) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ e
  apply Subtype.ext
  cases p with
  | zero => cases q <;> simp_all only [tag, reduceCtorEq]
  | some x y h =>
    cases q with
    | zero => contradiction
    | some u v k =>
      obtain ⟨rfl, hx⟩ := affine_two A h h₂ hp
      obtain ⟨rfl, hu⟩ := affine_two A k h₂ hq
      have ex : x = u := by
        simp only [tag, Option.some.injEq] at e
        split_ifs at e with a b
        · exact a.trans b.symm
        · have he : x = root A ↔ u = root A := by simpa using e
          by_cases hx' : x = root A
          · exact hx'.trans (he.mp hx').symm
          · have l := other_root A x (hx.resolve_left a) hx'
            have r := other_root A u (hu.resolve_left ‹u ≠ 0›) (he.not.mp hx')
            exact add_right_cancel (add_right_cancel (l.trans r.symm))
      subst u
      rfl

theorem doubling (h₂ : (2 : F) ≠ 0) : RankTwo (Points A) 2 := by
  have h := tag_injective A h₂
  refine ⟨Finite.of_injective _ h, (Nat.card_le_card_of_injective _ h).trans ?_⟩
  rw [Nat.card_eq_fintype_card]
  simp

theorem power_bound (h₂ : (2 : F) ≠ 0) (f : ℕ) :
    RankTwo (Points A) (2 ^ f) := (doubling A h₂).pow f

theorem full (h₂ : (2 : F) ≠ 0) {f : ℕ} (B : SIDH.Basis (Points A) (2 ^ f))
    (x : Points A) (hx : (2 ^ f : ℕ) • x = 0) :
    ∃! z, coordinates B z = x :=
  (power_bound A h₂ f).full B x hx

/-- The coordinate map with codomain restricted to the full torsion subgroup. -/
noncomputable def equivalence (h₂ : (2 : F) ≠ 0) {f : ℕ}
    (B : SIDH.Basis (Points A) (2 ^ f)) :
    ZMod (2 ^ f) × ZMod (2 ^ f) ≃ Killed (Points A) (2 ^ f) :=
  Equiv.ofBijective (combination B) ((power_bound A h₂ f).bijective B)

end Isogeny.Torsion
