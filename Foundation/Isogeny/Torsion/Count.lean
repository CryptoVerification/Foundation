module

public import Foundation.Isogeny.Torsion.Full
public import Mathlib.GroupTheory.Coset.Card

/-!
# Cardinality bounds for rational Montgomery groups
-/

@[expose] public section

namespace Isogeny.Torsion

variable {G : Type} [AddCommGroup G] {n : Nat}

theorem basis_dvd [NeZero n] (B : SIDH.Basis G n) : n ^ 2 ∣ Nat.card G := by
  have h := AddSubgroup.card_dvd_of_injective _ (coordinates_injective B)
  rwa [Nat.card_prod, Nat.card_zmod, ← sq] at h

variable {F : Type} [Field F] [Fintype F] (A : F)

private noncomputable def sign (y : F) : Bool :=
  decide (Fintype.equivFin F y ≤ Fintype.equivFin F (-y))

variable (E : WeierstrassCurve.Affine F)

private noncomputable def tag : E.Point → Option (F × Bool)
  | .zero => none
  | .some x y _ => some (x, sign y)

private theorem tag_injective (a : E.a₁ = 0) (b : E.a₃ = 0) : Function.Injective (tag E) := by
  intro x z h
  cases x with
  | zero => cases z <;> simp_all only [tag, reduceCtorEq]
  | some x y hp =>
    cases z with
    | zero => contradiction
    | some u v hq =>
      rw [tag, tag, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, s⟩ := h
      have eq : y ^ 2 = v ^ 2 := by
        have hy := hp.1
        have hv := hq.1
        simp [WeierstrassCurve.Affine.equation_iff, a, b] at hy hv
        exact hy.trans hv.symm
      have he : y = v := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
        · exact e
        · subst y
          rw [sign, sign, neg_neg, decide_eq_decide] at s
          exact (Fintype.equivFin F).injective (by omega)
      subst v
      rfl

/-- Bound the affine fibres by two, tracking infinity separately. -/
theorem affine_bound (a : E.a₁ = 0) (b : E.a₃ = 0) :
    Finite E.Point ∧ Nat.card E.Point ≤ Fintype.card F * 2 + 1 := by
  have h := tag_injective E a b
  exact ⟨Finite.of_injective _ h, by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ h⟩

theorem point_bound :
    Nat.card (Points A) ≤ Fintype.card F * 2 + 1 :=
  (affine_bound (montgomery A).toAffine rfl rfl).2

theorem finite : Finite (Points A) := (affine_bound (montgomery A).toAffine rfl rfl).1

/-- A basis covering more than half the possible points exhausts the group. -/
theorem card_of_basis [DecidableEq F] [NeZero n] (a : E.a₁ = 0) (b : E.a₃ = 0)
    (B : SIDH.Basis E.Point n) (h : Fintype.card F * 2 + 1 < 2 * n ^ 2) :
    Nat.card E.Point = n ^ 2 := by
  obtain ⟨fin, bound⟩ := affine_bound E a b
  exact Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (basis_dvd B) (bound.trans_lt h)

end Isogeny.Torsion
