import Foundation.Crypto.Semantics.Security.Quantitative
import Foundation.Crypto.Semantics.Security.Reduction
import Foundation.Logic.PredicateFunctor

/-! Quantitative reductions lift to the category of security problems
when they preserve admissibility and negligible profiles. The security
predicate is contravariant along these lifted arrows. -/

namespace CryptoLogic

open CategoryTheory Foundation.Logic
open scoped ENNReal

universe u

structure Problem where
  goal : CryptoGoal.{u}
  admissible : AdversaryClass goal

namespace Problem

structure Hom (X Y : Problem.{u}) where
  reduction : Reduction X.goal Y.goal
  preserves : reduction.PreservesAdmissibility X.admissible Y.admissible
  negligible : reduction.loss.PreservesNegligible

instance category : Category Problem.{u} where
  Hom := Hom
  id X := ⟨Reduction.id _, Reduction.id_preservesAdmissibility _ X.admissible,
    AdvantageBound.id_preservesNegligible⟩
  comp f g := ⟨f.reduction.comp g.reduction,
    Reduction.comp_preservesAdmissibility _ _ _ _ _ f.preserves g.preserves,
    AdvantageBound.comp_preservesNegligible _ _ f.negligible g.negligible⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def goals : Problem.{u} ⥤ CryptoGoal.{u} where
  obj := goal
  map := Hom.reduction
  map_id _ := rfl
  map_comp _ _ := rfl

def families := goals.{u} ⋙ CryptoGoal.families

def predicates := families.{u}.op ⋙ Pred.indexed

def secure (X : Problem.{u}) : Pred (InstanceFamily X.goal) :=
  SecureOnWithin X.goal X.admissible

def bounded (X : Problem.{u}) (ε : Nat → ℝ≥0∞) : Pred (InstanceFamily X.goal) :=
  fun F => BoundedByOnWithin X.goal X.admissible F ε

variable {X Y Z : Problem.{u}}

/-- The implication uses exactly the reindexed public family.
It need not hold in the converse direction. -/
theorem secure_pull (f : X ⟶ Y) :
    predicates.map f.op Y.secure ≤ X.secure :=
  fun F => (Hom.reduction f).secureOnWithin _ _ F (Hom.preserves f) (Hom.negligible f)

/-- A concrete bound pulls back along the same family map and the loss functor. -/
theorem bounded_pull (f : X ⟶ Y) (ε : Nat → ℝ≥0∞) :
    predicates.map f.op (Y.bounded ε) ≤
      X.bounded (CryptoGoal.losses.map (goals.map f).op ε) :=
  fun F => (Hom.reduction f).boundedOnWithin F (Hom.preserves f)

/-- The two-step proof and the composite have exactly the same premise. -/
theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (P : Pred (InstanceFamily Z.goal)) :
    predicates.map (f ≫ g).op P = predicates.map f.op (predicates.map g.op P) := rfl

/-- Quantifier form of security in the fiber over public families. -/
theorem secure_eq_forall (X : Problem.{u}) :
    X.secure = Pred.forallAlong (@Sigma.fst _ (AdversaryFamily X.goal))
      (fun pair => X.admissible.admissible pair.1 pair.2 →
        Negligible (advantageProfile X.goal pair.1 pair.2)) :=
  Pred.fiberAll_eq (AdversaryFamily X.goal)
    (fun F A => X.admissible.admissible F A → Negligible (advantageProfile X.goal F A))

end Problem
end CryptoLogic
