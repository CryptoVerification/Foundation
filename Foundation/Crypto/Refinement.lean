module

public import Foundation.Crypto.Category
public import Foundation.Logic.Polygraph.Occurrences

/-!
# Refinements by derived rules

Directed comparison of proof diagrams at one fixed interpretation. Keep the order and
multiplicity of occurrences, the typed code outputs, and the inequality on concrete loss
functions as separate obligations.
-/

@[expose] public section

namespace Crypto.Model
open CryptoLogic

open CategoryTheory
open scoped ENNReal

universe u v a b p

variable {K : CodeSystem} {L : Language.{a, b} K}
  {P : Params.{a, b, p} L} {S : Signature.{u, v} L}
  {Γ Δ Θ : Crypto.Context P} {A : Claim P}

/-- A proof whose conclusion is specified as a single bundled claim. -/
abbrev ProofAt (Γ : Crypto.Context P) (A : Claim P) :=
  Foundation.Logic.Derivation (presentation P) Γ A

/--
`Refinement M d e` means that `d` has the same emitted code and ordered hypothesis occurrences
as `e`, with loss at most that of `e` in model `M`.
-/
structure Refinement (M : Model P S) (d e : ProofAt Γ A) : Prop where
  /-- Both proof plans emit the same ordered programs on every input. -/
  codes : ∀ x, (Proof.plan d).emit x = (Proof.plan e).emit x
  /-- Both proofs use the same ordered hypothesis occurrences. -/
  occurrences : d.occurrences = e.occurrences
  /-- The first proof gives a bound no larger than the second. -/
  bound : M.loss d ≤ M.loss e

variable {M : Model P S} {d e f : ProofAt Γ A}

theorem Refinement.refl (M : Model P S) (d : ProofAt Γ A) : Refinement M d d :=
  ⟨fun _ => rfl, rfl, le_rfl⟩

theorem Refinement.trans (h : Refinement M d e) (k : Refinement M e f) :
    Refinement M d f :=
  ⟨fun x => (h.codes x).trans (k.codes x), h.occurrences.trans k.occurrences,
   h.bound.trans k.bound⟩

theorem Refinement.run (h : Refinement M d e) (code) :
    Proof.run d code = Proof.run e code := by
  unfold Proof.run
  rw [← Plan.emit_run, ← Plan.emit_run (Proof.plan e), h.codes]

theorem Refinement.cut (h : Refinement M d e)
    {r s : ∀ i, ProofAt Δ (Γ.claim i)} (arguments : ∀ i, Refinement M (r i) (s i)) :
    Refinement M (d.substitute r) (e.substitute s) := by
  constructor
  · intro x
    erw [Proof.plan_substitute, Proof.plan_substitute,
      Plan.emit_substitute, Plan.emit_substitute, h.codes]
    exact congrArg (List.flatMap · ((Proof.plan e).emit x))
      (funext fun i => (arguments i.1).codes i.2)
  · rw [Foundation.Logic.Derivation.occurrences_substitute,
      Foundation.Logic.Derivation.occurrences_substitute, h.occurrences]
    exact congrArg (List.flatMap · e.occurrences) (funext fun i => (arguments i).occurrences)
  · rw [M.loss_substitute, M.loss_substitute]
    exact LossTree.substitute_mono h.bound (fun i => (arguments i).bound)

/-- Compare parallel arrows one output position at a time. -/
def Compares (M : Model P S) (f g : Γ ⟶ Δ) : Prop :=
  ∀ i, Refinement M (f.forest i) (g.forest i)

theorem Compares.refl (M : Model P S) (f : Γ ⟶ Δ) : Compares M f f :=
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
theorem bounded_weaken (M : Model P S) (d : ProofAt Γ A)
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
def Resources (M : Model P S) (d e : ProofAt Γ A)
    (R : List (General.CertifiedOutput (M.context Γ)) →
      List (General.CertifiedOutput (M.context Γ)) → Prop) : Prop :=
  ∀ a (w : (S.interpret A.object).Witness (M.family A.family) a),
    R (M.runWitnesses d a w) (M.runWitnesses e a w)

end Crypto.Model
