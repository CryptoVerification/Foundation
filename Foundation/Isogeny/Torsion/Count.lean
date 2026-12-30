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

private noncomputable def tag : Points A → Option (F × Bool)
  | .zero => none
  | .some x y _ => some (x, sign y)

private theorem tag_injective : Function.Injective (tag A) := by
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
        simp [WeierstrassCurve.Affine.equation_iff, montgomery] at hy hv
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
theorem point_bound :
    Nat.card (Points A) ≤ Fintype.card F * 2 + 1 := by
  have h := Nat.card_le_card_of_injective _ (tag_injective A)
  simpa [Nat.card_eq_fintype_card] using h

theorem finite : Finite (Points A) := Finite.of_injective _ (tag_injective A)

end Isogeny.Torsion
