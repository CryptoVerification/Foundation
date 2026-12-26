import Foundation.Crypto.Logic.Presented.Category
import Foundation.Crypto.Meta.Polygraph.Normalization
import Foundation.Logic.Polygraph.Occurrences

/-! Directed comparison of proof diagrams at one fixed interpretation.
Keep the order and multiplicity of occurrences, the typed code outputs,
and the inequality on concrete loss functions as separate obligations. -/
namespace CryptoLogic.Presented.Interpretation

open CategoryTheory
open scoped ENNReal

universe u v a b p
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

variable {K : General.CodeSystem} {L : General.Language.{a,b} K}
  {P : Parameters.{a,b,p} L} {S : General.Signature.{u,v} L}
  {Γ Δ Θ : Presented.Context P} {A : Claim P}

abbrev ProofAt (Γ : Presented.Context P) (A : Claim P) :=
  Foundation.Logic.Derivation (presentation P) Γ A

structure Refinement (M : Interpretation P S) (d e : ProofAt Γ A) : Prop where
  codes : ∀ x, (Derivation.plan d).emit x = (Derivation.plan e).emit x
  occurrences : d.occurrences = e.occurrences
  bound : M.loss d ≤ M.loss e

variable {M : Interpretation P S} {d e f : ProofAt Γ A}

theorem Refinement.refl (M : Interpretation P S) (d : ProofAt Γ A) : Refinement M d d :=
  ⟨fun _ => rfl, rfl, le_rfl⟩

theorem Refinement.trans (h : Refinement M d e) (k : Refinement M e f) :
    Refinement M d f :=
  ⟨fun x => (h.codes x).trans (k.codes x), h.occurrences.trans k.occurrences,
   h.bound.trans k.bound⟩

theorem Refinement.run (h : Refinement M d e) (code) :
    Derivation.run d code = Derivation.run e code := by
  unfold Derivation.run
  rw [← General.Plan.emit_run, ← General.Plan.emit_run (Derivation.plan e), h.codes]

theorem Refinement.cut (h : Refinement M d e)
    {r s : ∀ i, ProofAt Δ (Γ.claim i)} (arguments : ∀ i, Refinement M (r i) (s i)) :
    Refinement M (d.substitute r) (e.substitute s) := by
  constructor
  · intro x
    rw [Derivation.plan_substitute, Derivation.plan_substitute,
      General.Plan.emit_substitute, General.Plan.emit_substitute, h.codes]
    exact congrArg (List.flatMap · ((Derivation.plan e).emit x))
      (funext fun i => (arguments i.1).codes i.2)
  · rw [Foundation.Logic.Derivation.occurrences_substitute,
      Foundation.Logic.Derivation.occurrences_substitute, h.occurrences]
    exact congrArg (List.flatMap · e.occurrences) (funext fun i => (arguments i).occurrences)
  · rw [M.loss_substitute, M.loss_substitute]
    exact LossTree.substitute_mono h.bound (fun i => (arguments i).bound)

/-- Compare parallel arrows one output position at a time. -/
def Compares (M : Interpretation P S) (f g : Γ ⟶ Δ) : Prop :=
  ∀ i, Refinement M (f.forest i) (g.forest i)

theorem Compares.refl (M : Interpretation P S) (f : Γ ⟶ Δ) : Compares M f f :=
  fun _ => Refinement.refl _ _

theorem Compares.trans {f g h : Γ ⟶ Δ} (p : Compares M f g) (q : Compares M g h) :
    Compares M f h := fun i => (p i).trans (q i)

theorem Compares.comp {f g : Γ ⟶ Δ} {h k : Δ ⟶ Θ} (p : Compares M f g) (q : Compares M h k) :
    Compares M (f ≫ h) (g ≫ k) := by
  intro i
  rw [Foundation.Logic.Context.forest_comp, Foundation.Logic.Context.forest_comp]
  exact (q i).cut p

theorem Compares.bounds_le {f g : Γ ⟶ Δ} (p : Compares M f g)
    (ε : Fin Γ.length → Nat → ℝ≥0∞) :
    M.bounds.map f ε ≤ M.bounds.map g ε :=
  fun i n => (p i).bound ε n

/-- Weaken to a larger estimate without requiring any second derivation. -/
theorem bounded_weaken (M : Interpretation P S) (d : ProofAt Γ A)
    (t : LossTree Γ.length) (comparison : M.loss d ≤ t) (ε)
    (h : ∀ i, (S.interpret (Γ.claim i).object).Bounded (M.family (Γ.claim i).family) (ε i)) :
    (S.interpret A.object).Bounded (M.family A.family) (t.eval ε) :=
  BoundedByOnWithin.mono (M.bounded d ε h) (comparison ε)

/-- Tightening requires an independent justification of the smaller estimate.
The left-hand derivation supplies it here. -/
theorem Refinement.certified (h : Refinement M d e) (ε)
    (hypotheses : ∀ i, (S.interpret (Γ.claim i).object).Bounded
      (M.family (Γ.claim i).family) (ε i)) :
    (S.interpret A.object).Bounded (M.family A.family) ((M.loss d).eval ε) ∧
      (M.loss d).eval ε ≤ (M.loss e).eval ε :=
  ⟨M.bounded d ε hypotheses, h.bound ε⟩

/-- Clients choose the resource observation on certified outputs of this
backend. There is no inferred comparison of heterogeneous cost units. -/
def Resources (M : Interpretation P S) (d e : ProofAt Γ A)
    (R : List (General.CertifiedOutput (M.context Γ)) →
      List (General.CertifiedOutput (M.context Γ)) → Prop) : Prop :=
  ∀ a (w : (S.interpret A.object).Witness (M.family A.family) a),
    R (M.runWitnesses d a w) (M.runWitnesses e a w)

end CryptoLogic.Presented.Interpretation

namespace CryptoLogic.Polygraph.Derivation

open Presented.Interpretation
universe u v a b p
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

variable {K : General.CodeSystem} {L : General.Language.{a,b} K}
  {P : Presented.Parameters.{a,b,p} L} {S : General.Signature.{u,v} L}
  {Γ : Presented.Context P} {X F} {d e : Derivation P Γ X F}

theorem structural_refines (path : StructuralPath d e) (M : Presented.Interpretation P S) :
    Refinement M (toPresented d) (toPresented e) ∧
    Refinement M (toPresented e) (toPresented d) ∧
    Resources M (toPresented d) (toPresented e) Eq := by
  rw [presented_eq path]
  exact ⟨Refinement.refl _ _, Refinement.refl _ _, fun _ _ => rfl⟩

end CryptoLogic.Polygraph.Derivation
