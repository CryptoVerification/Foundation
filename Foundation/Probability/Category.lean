module

public import Foundation.Probability.Kernel
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.Order.Category.PartOrd

/-!
# The category of discrete stochastic maps

Objects carry their sample spaces explicitly. Morphisms are kernels and composition computes
by `PMF.bind`. The resulting category is equivalent to both Kleisli constructions in Mathlib.
-/

@[expose] public section

open CategoryTheory

namespace Foundation.Probability

universe u

/--
The Kleisli category of discrete probability distributions. Morphisms are probability kernels.
-/
structure Stoch where
  /-- Regard a type as an object of the discrete stochastic category. -/
  of ::
  /-- The sample space of a stochastic object. -/
  carrier : Type u

namespace Stoch
noncomputable section

open scoped ENNReal

instance : Category Stoch.{u} where
  Hom X Y := Kernel X.carrier Y.carrier
  id _ := Kernel.det id
  comp f g := Kernel.seq f g
  id_comp := Kernel.id_seq
  comp_id := Kernel.seq_id
  assoc := Kernel.seq_assoc

/-- Forget the object wrapper to recover Mathlib's Kleisli category of the type monad. -/
def kleisliCatEquivalence : Stoch.{u} ≌ KleisliCat PMF.{u} where
  functor :=
    { obj := fun X => X.carrier
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  inverse :=
    { obj := fun X => of X
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp := fun X => Category.id_comp (𝟙 (KleisliCat.mk PMF X.carrier))

/-- The ordinary, category-theoretic Kleisli construction gives the same category. -/
def kleisliEquivalence : Stoch.{u} ≌ Kleisli (ofTypeMonad PMF) :=
  kleisliCatEquivalence.trans (kleisliCatEquivKleisli PMF)

theorem comp_eq {X Y Z : Stoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = Kernel.seq f g := rfl

/-- Agreement on all reachable intermediate states suffices for equal composites. -/
theorem comp_congr_of_support {X Y Z : Stoch.{u}} (p : X ⟶ Y) (f g : Y ⟶ Z)
    (h : ∀ x y, y ∈ (p x).support → f y = g y) : p ≫ f = p ≫ g :=
  Kernel.seq_congr_of_support p f g h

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
def stateEquiv (X : Type u) : PMF X ≃ (of PUnit.{u + 1} ⟶ of X) where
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
