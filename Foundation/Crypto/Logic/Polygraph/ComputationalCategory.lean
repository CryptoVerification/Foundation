module

public import Foundation.Crypto.Logic.Polygraph.ExperimentSyntax
public import Foundation.Crypto.Meta.General.ComparisonCategory

/-!
# The category of computational experiments

A computational experiment path gives a certified execution arrow.
After observing the four components of the registered comparison, its
image consists exactly of the quantitative arrows preserving negligibility.
-/

@[expose] public section

open Crypto (CodeSystem)

namespace CryptoLogic.Polygraph.Experiment.ComputationalPath
open CategoryTheory General

universe u v

variable {K : CodeSystem} {m n k : K.Machine}

section
variable {X : General.SecurityObject.{u, v} K m} {Y : General.SecurityObject.{u, v} K n}
    {Z : General.SecurityObject.{u, v} K k}

def arrow (p : ComputationalPath X Y) : CertifiedObject.of X ⟶ CertifiedObject.of Y :=
  p.eval.arrow

theorem arrow_identity (X : General.SecurityObject.{u, v} K m) : (identity X).arrow = 𝟙 _ := rfl

theorem arrow_comp (p : ComputationalPath X Y) (q : ComputationalPath Y Z) :
    (p.comp q).arrow = p.arrow ≫ q.arrow := rfl

theorem arrow_run (p : ComputationalPath X Y) (code : K.Code m) :
    p.arrow.implementation.chain.run code = p.eval.compiler.run code :=
  p.eval.arrow_run code

theorem arrow_problem (p : ComputationalPath X Y) :
    (CertifiedObject.problems K).map p.arrow = p.eval.asHom := rfl

theorem arrow_surjective :
    Function.Surjective (arrow (X := X) (Y := Y)) := by
  intro f
  exact ⟨.reduction f.asReduction, f.roundTrip⟩

end

section
variable {X : General.SecurityObject.{0, 0} K m} {Y : General.SecurityObject.{0, 0} K n}
    {Z : General.SecurityObject.{0, 0} K k}

def observed (p : ComputationalPath X Y) : QuantitativeObject.of X ⟶ QuantitativeObject.of Y :=
  p.eval.observed

theorem observe_arrow (p : ComputationalPath X Y) :
    (CertifiedObject.observe K).map p.arrow = p.observed := p.eval.observe_arrow

theorem observed_eq_iff (p q : ComputationalPath X Y) :
    p.observed = q.observed ↔ CertifiedComparison p.eval q.eval :=
  p.eval.observed_eq_iff q.eval

theorem observed_comp (p : ComputationalPath X Y) (q : ComputationalPath Y Z) :
    (p.comp q).observed = p.observed ≫ q.observed :=
  p.eval.observed_comp q.eval

/-- A concrete loss need not preserve negligible functions. This is the
precise extra condition for a path in the computational presentation. -/
theorem observed_iff (f : QuantitativeObject.of X ⟶ QuantitativeObject.of Y) :
    (∃ p : ComputationalPath X Y, p.observed = f) ↔ f.loss.PreservesNegligible := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.eval.negligible
  · obtain ⟨r, rfl⟩ := QuantitativeObject.represented f
    intro hr
    exact ⟨.reduction (r.promote hr), rfl⟩

def comparison (X : General.SecurityObject.{0, 0} K m) (Y : General.SecurityObject.{0, 0} K n) :
    Setoid (ComputationalPath X Y) where
  r p q := CertifiedComparison p.eval q.eval
  iseqv := ⟨fun p => (observed_eq_iff p p).mp rfl,
    fun {p q} h => (observed_eq_iff q p).mp ((observed_eq_iff p q).mpr h).symm,
    fun {p q r} h k => (observed_eq_iff p r).mp
      (((observed_eq_iff p q).mpr h).trans ((observed_eq_iff q r).mpr k))⟩

noncomputable def quotientEquiv (X : General.SecurityObject.{0, 0} K m)
    (Y : General.SecurityObject.{0, 0} K n) :
    Quotient (comparison X Y) ≃
      {f : QuantitativeObject.of X ⟶ QuantitativeObject.of Y // f.loss.PreservesNegligible} := by
  let map : Quotient (comparison X Y) →
      {f : QuantitativeObject.of X ⟶ QuantitativeObject.of Y // f.loss.PreservesNegligible} :=
    Quotient.lift (fun p => ⟨p.observed, p.eval.negligible⟩)
      (fun p q h => Subtype.ext ((observed_eq_iff p q).mpr h))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        intro h
        exact Quotient.sound ((observed_eq_iff p q).mp (congrArg Subtype.val h))
  · rintro ⟨f, h⟩
    obtain ⟨p, hp⟩ := (observed_iff f).mpr h
    exact ⟨Quotient.mk _ p, Subtype.ext hp⟩

end
end CryptoLogic.Polygraph.Experiment.ComputationalPath
