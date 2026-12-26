import Foundation.Crypto.Meta.LossTreeOrder
import Foundation.Crypto.Logic.Presented.Compilation
import Foundation.Crypto.Logic.Presented.Legacy
import Foundation.Crypto.Logic.Presented.Translation
import Foundation.Logic.Products

/-! The actual proof category for cryptographic signatures. A morphism has
separate interpretations as a tuple of machine-typed plans, a monotone
map on concrete advantages and a map on proofs of security. -/

namespace CryptoLogic

open CategoryTheory
open Foundation.Logic.Polygraph (Cell)
open scoped ENNReal

universe u v a b p
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

namespace Presented

variable {K : General.CodeSystem} {L : General.Language.{a, b} K}
  {P : Parameters.{a, b, p} L} {S : General.Signature.{u, v} L}

section
variable {Γ Δ : Presented.Context P}

/-- The code model agrees with functorial compilation on every output. -/
theorem compile_model (f : Γ ⟶ Δ) (i : Fin Δ.length) :
    ((codeModel P Γ.length).semantics.map f
      (PLift.up fun j code => [(j, ⟨L.machine (Γ.claim j).object, code⟩)])).down i =
      ((compile P).map f i).run := code_eval (f.forest i)

namespace Interpretation

/-- Simultaneous quantitative interpretation of a proof. -/
def bounds (M : Interpretation P S) : Presented.Context P ⥤ PartOrd.{0} where
  obj Γ := PartOrd.of (Fin Γ.length → Nat → ℝ≥0∞)
  map f := PartOrd.ofHom
    ⟨fun ε i n => (M.loss (f.forest i)).eval ε n, fun _ _ h i n => (M.loss (f.forest i)).eval_mono h n⟩
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro ε
    funext i n
    change (M.loss (Cell.forest (f ≫ g) i)).eval ε n = _
    rw [Foundation.Logic.Context.forest_comp, M.loss_substitute, LossTree.eval_substitute]
    rfl

theorem bounds_model (M : Interpretation P S) (f : Γ ⟶ Δ) (i : Fin Δ.length) :
    ((advantageModel P S Γ.length).semantics.map f (PLift.up fun j ε n => ε j n)).down i =
      fun ε => M.bounds.map f ε i := advantage_eval M (f.forest i)

theorem map_bounded (M : Interpretation P S) (f : Γ ⟶ Δ)
    (ε : Fin Γ.length → Nat → ℝ≥0∞)
    (h : ∀ i, (S.interpret (Γ.claim i).object).Bounded (M.family (Γ.claim i).family) (ε i)) :
    ∀ i, (S.interpret (Δ.claim i).object).Bounded (M.family (Δ.claim i).family)
      (M.bounds.map f ε i) := fun i => M.bounded (f.forest i) ε h

theorem map_negligible (M : Interpretation P S) (f : Γ ⟶ Δ)
    (ε : Fin Γ.length → Nat → ℝ≥0∞) (h : ∀ i, Negligible (ε i)) :
    ∀ i, Negligible (M.bounds.map f ε i) := fun i => M.loss_negligible (f.forest i) ε h

theorem map_secure (M : Interpretation P S) (f : Γ ⟶ Δ)
    (h : ∀ i, (S.interpret (Γ.claim i).object).Secure (M.family (Γ.claim i).family)) :
    ∀ i, (S.interpret (Δ.claim i).object).Secure (M.family (Δ.claim i).family) :=
  (M.securityModel.semantics.map f (PLift.up h)).down

end Interpretation
end

section
variable {Γ Δ : General.Context S} {X : L.Object} {F : InstanceFamily (S.interpret X).goal}

/-- Actual inverse maps, stronger than equivalence of derivability. -/
def treeEquiv (Γ : General.Context S) (X) (F : InstanceFamily (S.interpret X).goal) :
    General.Tree S Γ X F ≃ Proof (quoteContext Γ) X F :=
  Equiv.trans
    (show General.Tree S Γ X F ≃ Presented.Derivation (parameters S) (quoteContext Γ) X F from
      ⟨quote, (interpretation S).tree, tree_quote, quote_tree⟩)
    (Foundation.Logic.Derivation.arrowEquiv _ _)

theorem treeEquiv_forest (t : General.Tree S Γ X F) :
    Cell.forest (treeEquiv Γ X F t) = fun _ => quote t :=
  Foundation.Logic.Derivation.forest_arrow (quote t)

theorem treeEquiv_cut (t : General.Tree S Γ X F)
    (r : ∀ i, General.Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    treeEquiv Δ X F (t.substitute r) =
      (show quoteContext Δ ⟶ quoteContext Γ from Cell.ofForest fun i => quote (r i)) ≫
        treeEquiv Γ X F t := by
  apply Cell.ext
  rw [Foundation.Logic.Context.forest_comp, treeEquiv_forest, Cell.forest_ofForest,
    treeEquiv_forest, quote_substitute]

theorem treeEquiv_plan (t : General.Tree S Γ X F) :
    (compile (parameters S)).map (treeEquiv Γ X F t) (0 : Fin 1) = t.plan := by
  change Derivation.plan (Cell.forest (treeEquiv Γ X F t) 0) = _
  rw [treeEquiv_forest, quote_plan]

theorem treeEquiv_loss (t : General.Tree S Γ X F) :
    (interpretation S).loss (Cell.forest (treeEquiv Γ X F t) 0) = t.loss := by
  rw [treeEquiv_forest, quote_loss]

theorem treeEquiv_witnesses (t : General.Tree S Γ X F) (A) (W : (S.interpret X).Witness F A) :
    (interpretation S).runWitnesses (Cell.forest (treeEquiv Γ X F t) 0) A W =
      (General.Derivation.ofTreeAnalysis t).runWitnesses A W := by
  rw [treeEquiv_forest, quote_runWitnesses]

theorem proof_iff :
    Nonempty (Proof (quoteContext Γ) X F) ↔ Nonempty (General.Derivation S Γ X F) := by
  rw [← derivable_iff]
  exact (Foundation.Logic.Derivation.arrowEquiv _ _).symm.nonempty_congr

theorem proof_of_derivation (d : General.Derivation S Γ X F) :
    ∃ f : Proof (quoteContext Γ) X F,
      (compile (parameters S)).map f (0 : Fin 1) = d.plan ∧ ∀ c, Derivation.run (f.forest 0) c = d.run c := by
  obtain ⟨q, hp, h⟩ := reconstruct d
  refine ⟨q.arrow, ?_, ?_⟩
  · change Derivation.plan (Cell.forest q.arrow 0) = _
    rw [Foundation.Logic.Derivation.forest_arrow]
    exact hp
  · rw [Foundation.Logic.Derivation.forest_arrow]
    exact h

end
end Presented
end CryptoLogic

namespace CryptoLogic.Presented.Legacy

universe u v w a b
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

/-- The original native single-output certificate determines a morphism
with exactly the chosen input position and compiled program. -/
theorem unary_arrow {L : CryptoLogic.Language.{a, b}} {S : CryptoLogic.Signature.{u, v, w} L}
    {Γ : CryptoLogic.Context S} {X F} (d : CryptoLogic.Derivation S Γ X F) :
    ∃ f : Proof (P := parameters (General.Legacy.signature (General.Legacy.Unary.signature S)))
      (quoteContext (General.Legacy.context Γ)) X F,
      ∀ code, Presented.Derivation.run (f.forest 0) code =
        [(d.code.selected.val, ⟨General.Backends.Kind.native, d.compiler.run code⟩)] := by
  obtain ⟨q, hq⟩ := reconstruct_unary d
  refine ⟨q.arrow, ?_⟩
  rw [Foundation.Logic.Derivation.forest_arrow]
  exact hq

/-- No choice of representative can change the emitted programs. -/
theorem multi_arrow {L : CryptoLogic.MultiLanguage.{a, b}}
    {S : CryptoLogic.MultiSignature.{u, v, w} L} {Γ : CryptoLogic.Context S.unary} {X F}
    (d : CryptoLogic.MultiDerivation S Γ X F) :
    ∃ f : Proof (P := parameters (General.Legacy.signature S))
      (quoteContext (General.Legacy.context Γ)) X F,
      ∀ code, Presented.Derivation.run (f.forest 0) code =
        (d.run code).map (fun (i, output) => (i, ⟨General.Backends.Kind.native, output⟩)) := by
  obtain ⟨q, hq⟩ := reconstruct_multi d
  refine ⟨q.arrow, ?_⟩
  rw [Foundation.Logic.Derivation.forest_arrow]
  exact hq

end CryptoLogic.Presented.Legacy
