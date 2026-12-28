module

public import Foundation.Crypto.Logic.General.ExecutionRefinement
public import Foundation.Crypto.Meta.General.CompilerCategory
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The preorder of resource refinements

Resource conditions form a preorder under implication on actual executions.
Weakening and forgetting a condition leave the certified execution unchanged.
A resource-preserving reduction gives a commuting square over its original arrow.
-/

@[expose] public section

open Crypto (CodeSystem)

namespace CryptoLogic.General
open CategoryTheory

universe u v
variable {K : CodeSystem} {m n : K.Machine}
    {X : SecurityObject.{u, v} K m} {Y : SecurityObject.{u, v} K n}

structure Condition (X : SecurityObject.{u, v} K m) where
  test : X.Certificate

namespace Condition

instance (X : SecurityObject.{u, v} K m) : Preorder (Condition X) where
  le Q R := ∀ F c r, X.execution.ExecutesWithin F c r → Q.test F c r → R.test F c r
  le_refl _ _ _ _ _ h := h
  le_trans _ _ _ qr rs F c r e h := rs F c r e (qr F c r e h)

def refinements (X : SecurityObject.{u, v} K m) : Condition X ⥤ CertifiedObject.{u, v} K where
  obj Q := CertifiedObject.of (X.refine Q.test)
  map {Q R} h := (SecurityObject.weakenReduction Q.test R.test (leOfHom h)).arrow
  map_id _ := rfl
  map_comp _ _ := rfl

def forget (X : SecurityObject.{u, v} K m) :
    refinements X ⟶ (Functor.const (Condition X)).obj (CertifiedObject.of X) where
  app Q := (SecurityObject.forgetReduction Q.test).arrow
  naturality _ _ _ := rfl

/-- Given any implication on actual executions, security at the weaker
condition pulls back to security at the stronger one. -/
theorem secure_antitone {Q R : Condition X} (h : Q ≤ R) (F)
    (secure : (X.refine R.test).Secure F) : (X.refine Q.test).Secure F :=
  Problem.secure_pull ((CertifiedObject.problems K).map ((refinements X).map (homOfLE h))) F secure

/-- Adding a proved resource condition commutes with forgetting it after
running the same reduction. Equality includes the compiler chain and witnesses. -/
theorem refine_square (T : CertifiedReduction X Y) (Q : Condition X) (R : Condition Y)
    (resource : ∀ F A (W : X.Witness F A), Q.test F W.code W.resources →
      R.test (T.reduction.mapFamily F) (T.mapWitness F A W).code (T.mapWitness F A W).resources) :
    (T.refine Q.test R.test resource).arrow ≫ (forget Y).app R =
      (forget X).app Q ≫ T.arrow := by
  refine CertifiedObject.Hom.ext ?_ ?_
  · refine ExecutionObject.Hom.ext ?_ ?_ ?_
    · rfl
    · exact T.compiler.chain.append_nil
    · rfl
  · rfl

end Condition
end CryptoLogic.General
