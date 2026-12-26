import Foundation.Probability.Kernel
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Order.Category.PartOrd

/-! The discrete stochastic category and the contravariant functor of
nonnegative quantitative predicates. We use Mathlib's Kleisli category
directly, so its composition computes to the original `PMF.bind`. -/

open CategoryTheory

namespace Foundation.Probability

universe u

abbrev Stoch := KleisliCat PMF.{u}

namespace Stoch
noncomputable section

open scoped ENNReal

abbrev of (X : Type u) : Stoch.{u} := KleisliCat.mk PMF X
abbrev carrier (X : Stoch.{u}) : Type u := X

/-- The ordinary, category-theoretic Kleisli construction gives the same category. -/
def kleisliEquivalence : Stoch.{u} ≌ Kleisli (ofTypeMonad PMF) :=
  kleisliCatEquivKleisli PMF

theorem comp_eq {X Y Z : Stoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = Kernel.seq f g := rfl

/-- Embed deterministic substitutions into stochastic maps. -/
def deterministic : Type u ⥤ Stoch.{u} where
  obj := of
  map f := Kernel.det f
  map_id _ := rfl
  map_comp f g := (Kernel.det_seq f (Kernel.det g)).symm

/-- Predicate transformers compose in reverse order. -/
def expectations : (Stoch.{u})ᵒᵖ ⥤ PartOrd.{u} where
  obj X := PartOrd.of (carrier X.unop → ℝ≥0∞)
  map f := PartOrd.ofHom ⟨Kernel.wp f.unop, Kernel.wp_mono f.unop⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Kernel.wp_det id p
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Kernel.wp_seq g.unop f.unop p

/-- States as distributions and as arrows out of the monoidal unit. -/
def stateEquiv (X : Type u) : PMF X ≃ (of PUnit.{u+1} ⟶ of X) where
  toFun p := fun _ => p
  invFun f := f PUnit.unit
  left_inv _ := rfl
  right_inv _ := rfl

theorem state_comp {X Y : Type u} (p : PMF X) (f : of X ⟶ of Y) :
    stateEquiv X p ≫ f = stateEquiv Y (p.bind f) := rfl

/-- A deterministic bijection is a stochastic isomorphism. -/
def iso {X Y : Stoch.{u}} (e : carrier X ≃ carrier Y) : X ≅ Y where
  hom := Kernel.det e
  inv := Kernel.det e.symm
  hom_inv_id := by
    funext x
    change (PMF.pure (e x)).bind (Kernel.det e.symm) = PMF.pure x
    rw [PMF.pure_bind, Kernel.det, e.symm_apply_apply]
  inv_hom_id := by
    funext y
    change (PMF.pure (e.symm y)).bind (Kernel.det e) = PMF.pure y
    rw [PMF.pure_bind, Kernel.det, e.apply_symm_apply]

end
end Stoch
end Foundation.Probability
