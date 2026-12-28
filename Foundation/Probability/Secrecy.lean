module

public import Foundation.Probability.Markov

/-!
# Secrecy as factorization through discard

Exact secrecy as a factorization through discard. The structural rules hold in every Markov
category. Instantiation at PMFs recovers equality of output laws even after probabilistic
postprocessing.
-/

@[expose] public section

namespace Foundation.Probability

open CategoryTheory MonoidalCategory ComonObj

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MarkovCategory C]
  {W X Y Z : C}

/-- The channel discards its input and prepares a fixed output state. -/
def InputIndependent (f : X ⟶ Y) : Prop := ∃ σ : 𝟙_ C ⟶ Y, f = ε[X] ≫ σ

namespace InputIndependent

theorem pre {f : X ⟶ Y} (hf : InputIndependent f) (g : W ⟶ X) :
    InputIndependent (g ≫ f) := by
  obtain ⟨σ, rfl⟩ := hf
  exact ⟨σ, by rw [← Category.assoc, MarkovCategory.discard_natural]⟩

theorem post {f : X ⟶ Y} (hf : InputIndependent f) (g : Y ⟶ Z) :
    InputIndependent (f ≫ g) := by
  obtain ⟨σ, rfl⟩ := hf
  exact ⟨σ ≫ g, Category.assoc _ _ _⟩

theorem tensor {f : W ⟶ X} {g : Y ⟶ Z} (hf : InputIndependent f) (hg : InputIndependent g) :
    InputIndependent (f ⊗ₘ g) := by
  obtain ⟨σ, rfl⟩ := hf
  obtain ⟨τ, rfl⟩ := hg
  refine ⟨(λ_ (𝟙_ C)).inv ≫ (σ ⊗ₘ τ), ?_⟩
  rw [CopyDiscardCategory.discard_tensor, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom]

/-- The inputs can be correlated with a reference R. Equal reference
marginals suffice for equality of the entire observed joint outputs. -/
theorem withReference {R : C} {f : X ⟶ Y} (hf : InputIndependent f)
    {p q : W ⟶ R ⊗ X} (same : p ≫ (𝟙 R ⊗ₘ ε[X]) = q ≫ (𝟙 R ⊗ₘ ε[X])) :
    p ≫ (𝟙 R ⊗ₘ f) = q ≫ (𝟙 R ⊗ₘ f) := by
  obtain ⟨σ, rfl⟩ := hf
  have factor : (𝟙 R ⊗ₘ (ε[X] ≫ σ)) = (𝟙 R ⊗ₘ ε[X]) ≫ (𝟙 R ⊗ₘ σ) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [factor, ← Category.assoc, same, Category.assoc]

theorem stoch_iff {X Y : Stoch.{u}} (f : X ⟶ Y) :
    InputIndependent f ↔ ∃ p : PMF (Stoch.carrier Y), ∀ x, f x = p := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ PUnit.unit, fun _ => PMF.pure_bind _ _⟩
  · rintro ⟨p, h⟩
    refine ⟨fun _ => p, funext fun x => (h x).trans ?_⟩
    exact (PMF.pure_bind PUnit.unit (fun _ : PUnit.{u + 1} => p)).symm

theorem equal_laws {X Y : Stoch.{u}} {f : X ⟶ Y} (hf : InputIndependent f)
    (x x' : Stoch.carrier X) : f x = f x' := by
  obtain ⟨p, hp⟩ := (stoch_iff f).mp hf
  exact (hp x).trans (hp x').symm

end InputIndependent
end Foundation.Probability
