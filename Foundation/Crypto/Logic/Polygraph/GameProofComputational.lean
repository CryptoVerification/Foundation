module

public import Foundation.Crypto.Logic.Polygraph.ComputationalComparison
public import Foundation.Crypto.Logic.Polygraph.GameProofCategory
public import Foundation.Crypto.Logic.Polygraph.GameProofNormalization
public import Foundation.Crypto.Meta.General.ComparisonCategory
public import Foundation.Crypto.Meta.General.ResourceSecurity

/-!
# A computational interpretation of game proofs

A second interpretation of the same directed condition-bearing proof
syntax, now in certified computational reductions. Higher cells must preserve
the actual reduction outputs, programs, resources and loss functions.
Symbolic additive charge bags alone do NOT determine nonlinear computational
loss transformers. No statistical coupling is inferred from this model.
-/

@[expose] public section

open Crypto (CodeSystem)

namespace CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.Computational
open General
open scoped ENNReal
variable {Vertex Atom Requirement Budget RelatorId : Type} [DecidableEq Requirement]

structure Model (K : CodeSystem) (layout : Layout Vertex Atom Requirement Budget)
    (condition : Requirement → Prop) where
  machine : Vertex → K.Machine
  object : ∀ vertex, General.SecurityObject.{0, 0} K (machine vertex)
  atom : ∀ label, Holds condition (layout.needs label) →
    General.CertifiedReduction (object (layout.source label)) (object (layout.target label))

def evaluate {K : CodeSystem} {layout : Layout Vertex Atom Requirement Budget}
    {condition : Requirement → Prop}
    (model : Model K layout condition) : {a b : Vertex} → (plan : Plan layout a b) →
    Holds condition (plan.needs layout) → General.CertifiedReduction
      (model.object a) (model.object b)
  | _, _, .identity vertex, _ => .id (model.object vertex)
  | _, _, .atom label, proof => model.atom label proof
  | _, _, .seq first second, proof =>
      (evaluate model first (proof.restrict Finset.subset_union_left)).comp
        (evaluate model second (proof.restrict Finset.subset_union_right))

structure HigherModel (K : CodeSystem) (layout : Layout Vertex Atom Requirement Budget)
    (relators : RelatorId → Relator layout) (condition : Requirement → Prop) where
  base : Model K layout condition
  comparison : ∀ label (left : Holds condition ((relators label).left.needs layout))
    (right : Holds condition ((relators label).right.needs layout)),
      Holds condition ((relators label).needs) →
    General.CertifiedComparison (evaluate base (relators label).left left)
      (evaluate base (relators label).right right)

/-- The checked-plan functor uses exactly this model's comparison on generators. -/
def HigherModel.action {K : CodeSystem} {layout : Layout Vertex Atom Requirement Budget}
    {relators : RelatorId → Relator layout} {condition : Requirement → Prop}
    (model : HigherModel K layout relators condition) :
    Action relators condition (General.QuantitativeObject K) where
  obj i := General.QuantitativeObject.of (model.base.object i)
  map p h := (evaluate model.base p h).observed
  identity _ _ := rfl
  seq _ _ _ := rfl
  rule label hl hr h := (General.CertifiedReduction.observed_eq_iff _ _).mpr
    (model.comparison label hl hr h)

theorem evaluateCell {K : CodeSystem} {layout : Layout Vertex Atom Requirement Budget}
    {relators : RelatorId → Relator layout} {condition : Requirement → Prop}
    (model : HigherModel K layout relators condition) : {a b : Vertex} →
      {first second : Plan layout a b} →
    (cell : Cell layout relators first second) →
      (proof : Holds condition (cell.needs layout relators)) →
    General.CertifiedComparison
      (evaluate model.base first (proof.restrict (cell.endpoint_needs layout relators).1))
      (evaluate model.base second (proof.restrict (cell.endpoint_needs layout relators).2)) :=
  fun cell proof => (General.CertifiedReduction.observed_eq_iff _ _).mp
    (model.action.map_cell cell proof)

theorem secure {K : CodeSystem} {layout : Layout Vertex Atom Requirement Budget}
    {condition : Requirement → Prop}
    (model : Model K layout condition) {a b : Vertex} (plan : Plan layout a b)
    (proof : Holds condition (plan.needs layout)) (family)
    (hypothesis : (model.object b).Secure
      ((evaluate model plan proof).reduction.mapFamily family)) :
    (model.object a).Secure family :=
  (evaluate model plan proof).secure family hypothesis

theorem bounded {K : CodeSystem} {layout : Layout Vertex Atom Requirement Budget}
    {condition : Requirement → Prop}
    (model : Model K layout condition) {a b : Vertex} (plan : Plan layout a b)
    (proof : Holds condition (plan.needs layout)) (family ε)
    (hypothesis : (model.object b).Bounded
      ((evaluate model plan proof).reduction.mapFamily family) ε) :
    (model.object a).Bounded family (fun n =>
      (evaluate model plan proof).reduction.loss.eval n (ε n)) :=
  (evaluate model plan proof).bounded family ε hypothesis

theorem repaired_comparison {K : CodeSystem} {layout : Layout Vertex Atom Requirement Budget}
    {relators : RelatorId → Relator layout} {old updated : Requirement → Prop}
    (model : HigherModel K layout relators updated) {a b : Vertex} {first second : Plan layout a b}
    (cell : Cell layout relators first second) (changed : Finset Requirement)
    (cached : Holds old (cell.needs layout relators))
    (unchanged : ∀ label ∉ changed, old label → updated label)
    (rechecked : Holds updated (cell.fresh layout relators changed)) :
    let proof := repair cached unchanged rechecked
    General.CertifiedComparison
      (evaluate model.base first (proof.restrict (cell.endpoint_needs layout relators).1))
      (evaluate model.base second (proof.restrict (cell.endpoint_needs layout relators).2)) :=
  evaluateCell model cell (repair cached unchanged rechecked)

end CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.Computational
