module

public import Foundation.Logic.ModelEquivalence

/-!
# Representation of natural proof operations

A proof-relevant completeness theorem for the rule presentation. A uniform transformation of
environments, natural in all type-valued models of the specified size, is represented by a
unique proof diagram. The term model at the input context provides the representing diagram.
-/

@[expose] public section

namespace Foundation.Logic.Context

open CategoryTheory CategoryTheory.Limits
open Polygraph (Cell)

universe j r

variable {T : Presentation.{j, r}} {Γ Δ Θ : Context T}

/-- An environment varies covariantly in the model. The chosen universe
contains the free model on every context. -/
def environments (Γ : Context T) : Model.{j, r, max j r + 1} T ⥤ Type (max j r) where
  obj M := M.Env Γ
  map h := h.components.app Γ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Act on environments in every model by evaluating the context morphism. -/
def action (f : Γ ⟶ Δ) : Γ.environments ⟶ Δ.environments where
  app M := M.values.map f
  naturality _ _ h := (h.components.naturality f).symm

/-- The functor sending contexts to their environment functors on models. -/
def interpretations (T : Presentation.{j, r}) :
    Context T ⥤ Model.{j, r, max j r + 1} T ⥤ Type (max j r) where
  obj := environments
  map := action
  map_id X := by
    apply NatTrans.ext
    funext M
    exact M.values.map_id X
  map_comp f g := by
    apply NatTrans.ext
    funext M
    exact M.values.map_comp f g

/-- The universal environment lists the actual formal hypotheses. -/
def generic (Γ : Context T) : (Model.termModel T Γ).Env Γ :=
  fun i => Derivation.hypothesis i

/-- Evaluate a polymorphic transformation once on the free term model. -/
def recover (η : Γ.environments ⟶ Δ.environments) : Γ ⟶ Δ :=
  Cell.ofForest (η.app (Model.termModel T Γ) Γ.generic)

theorem action_recover (η : Γ.environments ⟶ Δ.environments) :
    action (recover η) = η := by
  apply NatTrans.ext
  funext M
  apply ConcreteCategory.hom_ext
  intro e
  have h := ConcreteCategory.congr_hom (η.naturality
    (show Model.termModel T Γ ⟶ M from Model.interpretation (Γ := Γ) M e)) Γ.generic
  change Cell.eval M (recover η) e = η.app M e
  unfold Cell.eval recover
  erw [Cell.forest_ofForest]
  exact h.symm

theorem action_injective (f g : Γ ⟶ Δ) (h : action f = action g) : f = g := by
  apply (Cell.eq_iff_all_models _ _).mpr
  intro M e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h M) e

theorem recover_action (f : Γ ⟶ Δ) : recover (action f) = f :=
  action_injective _ _ (action_recover _)

/-- Recover a context morphism from its natural action on environments in all models. -/
def representation (Γ Δ : Context T) :
    (Γ ⟶ Δ) ≃ (Γ.environments ⟶ Δ.environments) :=
  ⟨action, recover, recover_action, action_recover⟩

instance (T : Presentation.{j, r}) : (interpretations T).Full where
  map_surjective _ := ⟨recover _, action_recover _⟩

instance (T : Presentation.{j, r}) : (interpretations T).Faithful where
  map_injective := action_injective _ _

theorem recover_comp (η : Γ.environments ⟶ Δ.environments) (θ : Δ.environments ⟶ Θ.environments) :
    recover (η ≫ θ) = recover η ≫ recover θ := by
  apply action_injective
  rw [action_recover]
  exact (congrArg₂ (· ≫ ·) (action_recover η) (action_recover θ)).symm.trans
    ((interpretations T).map_comp (recover η) (recover θ)).symm

/-- Existence of a diagram is detected by all finite-product-preserving
models, since these include evaluation in the free model. -/
theorem hom_nonempty_iff (Γ Δ : Context T) :
    Nonempty (Γ ⟶ Δ) ↔ ∀ F : Context T ⥤ Type (max j r), PreservesFiniteProducts F →
      Nonempty (F.obj Γ) → Nonempty (F.obj Δ) := by
  constructor
  · exact fun ⟨f⟩ F _ => Nonempty.map (F.map f)
  · intro h
    obtain ⟨e⟩ := h (Model.termModel T Γ).values (by infer_instance) ⟨Γ.generic⟩
    exact ⟨Cell.ofForest e⟩

end Foundation.Logic.Context
