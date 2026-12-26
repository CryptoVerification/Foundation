import Foundation.Logic.Predicate
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Order.Category.PartOrd

/-! Bundled first-order predicate semantics: an indexed partial order,
two adjunctions, and change of base along actual pullbacks. -/

namespace Foundation.Logic.Pred

open CategoryTheory

universe u v

def indexed : (Type u)ᵒᵖ ⥤ PartOrd.{u} where
  obj X := PartOrd.of (Pred X.unop)
  map f := PartOrd.ofHom (pull f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X : Type u} {Y : Type v}

-- Use entailment as the hom relation, avoiding the competing Pi category.
local instance fiberCategory (X : Type*) : Category (Pred X) := Preorder.smallCategory _

/-- The left and right adjoints may change universe level. -/
def existential (f : X → Y) : Pred X ⥤ Pred Y := (exists_pull f).monotone_l.functor
def universal (f : X → Y) : Pred X ⥤ Pred Y := (pull_forall f).monotone_u.functor

def existentialAdjunction (f : X → Y) : existential f ⊣ (pull f).toFunctor :=
  (exists_pull f).adjunction

def universalAdjunction (f : X → Y) : (pull f).toFunctor ⊣ universal f :=
  (pull_forall f).adjunction

theorem pull_logic (f : X → Y) (P Q : Pred Y) :
    pull f (⊤ : Pred Y) = ⊤ ∧ pull f (⊥ : Pred Y) = ⊥ ∧
    pull f (P ⊓ Q) = pull f P ⊓ pull f Q ∧
    pull f (P ⊔ Q) = pull f P ⊔ pull f Q ∧
    pull f (implies P Q) = implies (pull f P) (pull f Q) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Substitute parameters before or after binding a variable. This holds
for both quantifiers, including over empty fibers. -/
theorem beckChevalley {W X Y Z : Type u} {f : X ⟶ Y} {g : Z ⟶ Y}
    {a : W ⟶ X} {b : W ⟶ Z} (square : IsPullback a b f g) (P : Pred X) :
    pull g (existsAlong f P) = existsAlong b (pull a P) ∧
    pull g (forallAlong f P) = forallAlong b (pull a P) := by
  refine baseChange f g a b (fun w => ConcreteCategory.congr_hom square.w w) ?_ P
  intro x z hx
  let l : PUnit.{u+1} ⟶ X := ↾fun _ => x
  let r : PUnit.{u+1} ⟶ Z := ↾fun _ => z
  have h : l ≫ f = r ≫ g := ConcreteCategory.hom_ext _ _ fun _ => hx
  obtain ⟨k, kl, kr⟩ := square.exists_lift l r h
  exact ⟨k PUnit.unit, ConcreteCategory.congr_hom kl PUnit.unit,
    ConcreteCategory.congr_hom kr PUnit.unit⟩

end Foundation.Logic.Pred
