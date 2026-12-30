module

public import Foundation.Isogeny.SQIsign.Curves
public import Foundation.Isogeny.SQIsign.Wire.Bridge

/-!
# Montgomery coefficients in SQIsign public keys and signatures

Interpret the two residues in the same quadratic field used to certify
the base curve. Curve membership is a mathematical test, with no runtime claim.
-/

@[expose] public section

namespace SQIsign.Field

open Isogeny Wire
open scoped Isogeny.Modulus Classical
noncomputable section

variable (P : Parameters) [Modulus P.p]

/-- Least residues of the real and imaginary components, in wire order. -/
def residues : K P.p ≃ Coefficient P :=
  let reduce := (ZMod.finEquiv P.p).toEquiv.symm
  (QuadraticAlgebra.equivProd (-1) 0).trans (Equiv.prodCongr reduce reduce)

/-- Partial decoding checks smoothness and supersingularity. -/
def representation : Representation (Curve P.p) (Coefficient P) where
  put a := residues P a.val
  get b :=
    let x := (residues P).symm b
    if h : x ^ 2 ≠ 4 ∧ P.p ∣ affineCount x then some ⟨x, h⟩ else none
  get_put a := by simp [a.property]
  put_get b a h := by
    dsimp only at h
    split at h
    · cases h
      exact Equiv.apply_symm_apply _ _
    · contradiction

theorem accepted (b : Coefficient P) :
    (∃ a, (representation P).get b = some a) ↔
      let x := (residues P).symm b
      x ^ 2 ≠ 4 ∧ P.p ∣ affineCount x := by
  simp only [representation]
  split <;> simp_all

/-- The base curve is decoded from the pair of zero residues. -/
theorem decode_origin : (representation P).get (0, 0) = some (origin P.p) := by
  have h : (representation P).put (origin P.p) = (0, 0) := by
    apply Prod.ext <;> exact (ZMod.finEquiv P.p).symm.map_zero
  rw [← h, Representation.get_put]

/-- Supply a wire interface for any suite over these curves and single-byte hints. -/
def interface {S : Suite} [Modulus S.params.p]
    (curves : S.Curve ≃ Curve S.params.p) (hints : S.BasisHint ≃ Hint) : Interface S where
  curve := {
    put := (representation S.params).put ∘ curves
    get := fun b => ((representation S.params).get b).map curves.symm
    get_put := by intro a; simp [Representation.get_put]
    put_get := by
      intro b a h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact Representation.put_get _ _ _ hx
  }
  basis := ⟨hints, fun h => some (hints.symm h), fun _ => by simp,
    fun h x e => by cases e; simp⟩

end
end SQIsign.Field
