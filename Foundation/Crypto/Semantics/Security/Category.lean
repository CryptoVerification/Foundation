module

public import Foundation.Crypto.Semantics.Security.Quantitative
public import Foundation.Crypto.Semantics.Security.Reduction
public import Foundation.Logic.PredicateFunctor

/-!
# The category of security problems

Quantitative reductions lift to the category of security problems when they preserve
admissibility and negligible profiles. The security predicate is contravariant along these
lifted arrows.
-/

@[expose] public section

namespace CryptoLogic

open CategoryTheory Foundation.Logic
open scoped ENNReal

universe u

/-- A quantitative goal together with a choice of admissible adversary families. -/
structure Problem where
  /-- The advantage experiment underlying this object. -/
  goal : CryptoGoal.{u}
  /-- The class of adversary families for which security is asserted. -/
  admissible : AdversaryClass goal

namespace Problem

/--
A reduction preserving admissibility and carrying negligible target advantage to a negligible
source bound.
-/
structure Hom (X Y : Problem.{u}) where
  /-- Translate instances and adversaries with a certified advantage bound. -/
  reduction : Reduction X.goal Y.goal
  /-- The reduction respects the two admissibility predicates. -/
  preserves : reduction.PreservesAdmissibility X.admissible Y.admissible
  /-- Applying the loss to a negligible bound gives a negligible bound. -/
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

/-- Forget the admissibility predicate and the proofs of preservation. -/
def goals : Problem.{u} ⥤ CryptoGoal.{u} where
  obj := goal
  map := Hom.reduction
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Send each problem to its type of instance families and each reduction to the induced map. -/
def families := goals.{u} ⋙ CryptoGoal.families

/-- Pull back predicates on instance families along reductions. -/
def predicates := families.{u}.op ⋙ Pred.indexed

/-- The predicate of asymptotic security against the admissible adversaries of the problem. -/
def secure (X : Problem.{u}) : Pred (InstanceFamily X.goal) :=
  SecureOnWithin X.goal X.admissible

/-- The predicate of having advantage bounded by `ε` against all admissible adversary families. -/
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
