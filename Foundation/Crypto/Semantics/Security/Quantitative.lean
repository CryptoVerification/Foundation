module

public import Foundation.Crypto.Core.Relation.Equivalence
public import Foundation.Crypto.Semantics.Resource.Reduction
public import Mathlib.Order.Category.PartOrd

/-!
# The category of quantitative goals

The category of quantitative goals. A morphism remembers the actual instance and adversary
transformations and its loss. Admissibility and negligibility are additional structure, supplied
in Security.Category.
-/

@[expose] public section

open CategoryTheory
open scoped ENNReal

universe u

namespace CryptoGoal

instance category : Category CryptoGoal.{u} where
  Hom := Reduction
  id := Reduction.id
  comp := Reduction.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem reducesTo_iff (P Q : CryptoGoal.{u}) :
    ReducesTo P Q ↔ Nonempty (P ⟶ Q) := Iff.rfl

/-- Mutual reducibility is weaker data than an isomorphism. -/
theorem equivalent_iff (P Q : CryptoGoal.{u}) :
    Equivalent P Q ↔ Nonempty (P ⟶ Q) ∧ Nonempty (Q ⟶ P) := Iff.rfl

/-- The functor taking a quantitative goal to its instance families. -/
def families : CryptoGoal.{u} ⥤ Type u where
  obj := InstanceFamily
  map R := ↾(Reduction.mapFamily R)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Keep the dependent type of an adversary over its chosen public family. -/
def experiments : CryptoGoal.{u} ⥤ Type u where
  obj P := Σ F, AdversaryFamily P F
  map R := ↾fun x => ⟨Reduction.mapFamily R x.1, Reduction.mapAdversaryFamily R x.1 x.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Project an experiment to its instance family, naturally in the goal. -/
def familyProjection : experiments.{u} ⟶ families.{u} where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

/-- Loss acts on bounds in the direction opposite to the code transform. -/
def losses : (CryptoGoal.{u})ᵒᵖ ⥤ PartOrd.{0} where
  obj _ := PartOrd.of (Nat → ℝ≥0∞)
  map f := PartOrd.ofHom
    ⟨fun ε n => (Reduction.loss f.unop).eval n (ε n),
      fun _ _ h n => (Reduction.loss f.unop).monotone n (h n)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A pointwise inequality, not an equality of advantages. -/
theorem advantage_lax {P Q : CryptoGoal.{u}} (f : P ⟶ Q) (x : experiments.obj P) :
    advantageProfile P x.1 x.2 ≤
      losses.map f.op (advantageProfile Q (experiments.map f x).1 (experiments.map f x).2) :=
  Reduction.advantageProfile_le f _ _

end CryptoGoal
