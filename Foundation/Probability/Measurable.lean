module

public import Foundation.Probability.Category
public import Mathlib.Probability.Kernel.Category.Stoch

/-!
# From discrete distributions to measurable Markov kernels

Relate the discrete PMF model to mathlib's category of Markov kernels
on measurable spaces. The functor is faithful for all carriers. For a
countable output carrier we obtain a bijection on arrows.
-/

@[expose] public section

namespace Foundation.Probability

open CategoryTheory MeasureTheory
open scoped ENNReal
noncomputable section

namespace Kernel
variable {X : Type*} [MeasurableSpace X]

/-- Decomposition as a sum of weighted point masses. The index type itself
can be uncountable. -/
theorem measure_eq_sum (p : PMF X) :
    p.toMeasure = Measure.sum (fun x => p x • Measure.dirac x) := by
  classical
  apply Measure.ext
  intro s hs
  rw [p.toMeasure_apply hs, Measure.sum_apply _ hs]
  apply tsum_congr
  intro x
  rw [Measure.smul_apply, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- The nonnegative predicate transformer is integration in the ambient
category, including for unbounded tests. -/
theorem lintegral_state [MeasurableSingletonClass X] (p : PMF X) (q : X → ℝ≥0∞) :
    ∫⁻ x, q x ∂p.toMeasure = wp (state p) q () := by
  rw [measure_eq_sum, lintegral_sum_measure]
  apply tsum_congr
  intro x
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

end Kernel

namespace Stoch
universe u

/-- Give a type its full sigma algebra. No ambient measurable-space instance
is assumed or changed. -/
def space (X : Stoch.{u}) : SFinKer.{u} := @SFinKer.of (carrier X) ⊤

instance discreteSpace (X : Stoch.{u}) : DiscreteMeasurableSpace (space X).carrier :=
  ⟨fun _ => trivial⟩

abbrev discrete (X : Stoch.{u}) : _root_.Stoch.{u} := ⟨space X⟩

variable {X Y Z : Stoch.{u}}

def asKernel (f : X ⟶ Y) : ProbabilityTheory.Kernel (space X) (space Y) where
  toFun x := @PMF.toMeasure (space Y) _ (f x)
  measurable' := Measurable.of_discrete

instance asKernel_markov (f : X ⟶ Y) : ProbabilityTheory.IsMarkovKernel (asKernel f) where
  isProbabilityMeasure x :=
    PMF.toMeasure.isProbabilityMeasure (α := (space Y).carrier) (f x)

def asHom (f : X ⟶ Y) : discrete X ⟶ discrete Y :=
  ⟨⟨asKernel f, inferInstance⟩, show ProbabilityTheory.IsMarkovKernel
    (asKernel f) from inferInstance⟩

theorem lintegral_map (f : X ⟶ Y) (x : carrier X) (q : carrier Y → ℝ≥0∞) :
    ∫⁻ y, q y ∂(asKernel f x) = Kernel.wp f q x :=
  Kernel.lintegral_state (X := (space Y).carrier) (f x) q

theorem measure_test (f : X ⟶ Y) (x : carrier X) (P : carrier Y → Prop) :
    asKernel f x {y | P y} = Kernel.test f P x :=
  PMF.toMeasure_apply_eq_toOuterMeasure_apply (α := (space Y).carrier)
    (f x) MeasurableSet.of_discrete

theorem asHom_id (X : Stoch.{u}) : asHom (𝟙 X) = 𝟙 (discrete X) := by
  apply WideSubcategory.hom_ext
  apply SFinKer.hom_ext
  apply ProbabilityTheory.Kernel.ext
  intro x
  exact (PMF.toMeasure_pure x).trans (ProbabilityTheory.Kernel.id_apply x).symm

theorem asHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : asHom (f ≫ g) = asHom f ≫ asHom g := by
  apply WideSubcategory.hom_ext
  apply SFinKer.hom_ext
  apply ProbabilityTheory.Kernel.ext
  intro x
  apply Measure.ext
  intro s hs
  exact (PMF.toMeasure_bind_apply (β := (space Z).carrier) (f x) g s hs).trans
    (((ProbabilityTheory.Kernel.comp_apply' (asKernel g) (asKernel f) x hs).trans
      (lintegral_map f x (fun y => asKernel g y s))).symm)

def measurable : Stoch.{u} ⥤ _root_.Stoch.{u} where
  obj := discrete
  map := asHom
  map_id := asHom_id
  map_comp := asHom_comp

instance : measurable.Faithful where
  map_injective := by
    intro X Y f g h
    funext x
    apply PMF.toMeasure_injective (α := (space Y).carrier)
    exact congrArg (fun k : discrete X ⟶ discrete Y => k.hom.hom x) h

/-- A discrete Markov kernel gives a probability measure at every input. -/
theorem isProbabilityMeasure_apply (k : discrete X ⟶ discrete Y) (x : carrier X) :
    IsProbabilityMeasure (k.hom.hom x) :=
  @ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure _ _ _ _ k.hom.hom k.property x

def fromHom [Countable (carrier Y)] (k : discrete X ⟶ discrete Y) : X ⟶ Y := fun x => by
  letI : Countable (space Y).carrier := ‹Countable (carrier Y)›
  letI := isProbabilityMeasure_apply k x
  exact (k.hom.hom x).toPMF

theorem asHom_fromHom [Countable (carrier Y)] (k : discrete X ⟶ discrete Y) :
    asHom (fromHom k) = k := by
  apply WideSubcategory.hom_ext
  apply SFinKer.hom_ext
  apply ProbabilityTheory.Kernel.ext
  intro x
  let : Countable (space Y).carrier := ‹Countable (carrier Y)›
  let := isProbabilityMeasure_apply k x
  exact Measure.toPMF_toMeasure (k.hom.hom x)

/-- The countability restriction is on the output only. -/
def homEquiv (X Y : Stoch.{u}) [Countable (carrier Y)] :
    (X ⟶ Y) ≃ (discrete X ⟶ discrete Y) where
  toFun := asHom
  invFun := fromHom
  left_inv f := measurable.map_injective (asHom_fromHom (asHom f))
  right_inv := asHom_fromHom

end Stoch
end
end Foundation.Probability
