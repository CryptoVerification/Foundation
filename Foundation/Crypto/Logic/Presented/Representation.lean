import Foundation.Crypto.Logic.Presented.Category
import Foundation.Logic.Representation

/-! An implementation of a cryptographic rule tree is fully determined by
its natural action on environments of *all* models of the registered
presentation. Recovering a tree also recovers its ordered compiler plan,
loss expression, and transformation of execution witnesses. -/

namespace CryptoLogic.Presented
open CategoryTheory Foundation.Logic.Context
open Foundation.Logic.Polygraph (Cell)

universe u v a b p
set_option backward.isDefEq.respectTransparency false
set_option linter.checkUnivs false

variable {K : General.CodeSystem} {L : General.Language.{a, b} K}
  {P : Parameters.{a, b, p} L} {S : General.Signature.{u, v} L}

/-- Polymorphic in the model, including the free model at the input context. -/
abbrev NaturalProof (Γ : Presented.Context P) (X : L.Object) (F : P.Family X) :=
  environments Γ ⟶ environments (singleton (T := presentation P) ⟨X, F⟩)

def proofEquiv (Γ : Presented.Context P) (X : L.Object) (F : P.Family X) :
    Proof Γ X F ≃ NaturalProof Γ X F :=
  representation _ _

def naturalEquiv (Γ : General.Context S) (X : L.Object) (F : InstanceFamily (S.interpret X).goal) :
    General.Tree S Γ X F ≃ NaturalProof (quoteContext Γ) X F :=
  (treeEquiv Γ X F).trans (proofEquiv _ _ _)

section
variable {Γ Δ : General.Context S} {X : L.Object} {F : InstanceFamily (S.interpret X).goal}

theorem natural_cut (t : General.Tree S Γ X F)
    (r : ∀ i, General.Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    naturalEquiv Δ X F (t.substitute r) =
      action (show quoteContext Δ ⟶ quoteContext Γ from Cell.ofForest fun i => quote (r i)) ≫
        naturalEquiv Γ X F t := by
  change action (treeEquiv Δ X F (t.substitute r)) = _
  rw [treeEquiv_cut]
  exact (interpretations (presentation (parameters S))).map_comp _ _

theorem natural_derivable_iff :
    Nonempty (NaturalProof (quoteContext Γ) X F) ↔ Nonempty (General.Derivation S Γ X F) :=
  (proofEquiv (quoteContext Γ) X F).symm.nonempty_congr.trans proof_iff

theorem recover_tree (t : General.Tree S Γ X F) :
    recover (naturalEquiv Γ X F t) = treeEquiv Γ X F t := recover_action _

theorem natural_plan (t : General.Tree S Γ X F) :
    (compile (parameters S)).map (recover (naturalEquiv Γ X F t)) (0 : Fin 1) = t.plan := by
  rw [recover_tree, treeEquiv_plan]

theorem natural_loss (t : General.Tree S Γ X F) :
    (interpretation S).loss (Cell.forest (recover (naturalEquiv Γ X F t)) 0) = t.loss := by
  rw [recover_tree, treeEquiv_loss]

theorem natural_witnesses (t : General.Tree S Γ X F) (A) (W : (S.interpret X).Witness F A) :
    (interpretation S).runWitnesses (Cell.forest (recover (naturalEquiv Γ X F t)) 0) A W =
      (General.Derivation.ofTreeAnalysis t).runWitnesses A W := by
  rw [recover_tree, treeEquiv_witnesses]

/-- Uniform validity covers every interpretation of the given rule
presentation at the free model's universe, including the term model itself. -/
theorem derivable_iff_all_models :
    Nonempty (General.Derivation S Γ X F) ↔
      ∀ M : Presented.Context (parameters S) ⥤ Type (max a b u),
      Limits.PreservesFiniteProducts M →
      Nonempty (M.obj (quoteContext Γ)) →
      Nonempty (M.obj (singleton (T := presentation (parameters S)) ⟨X, F⟩)) :=
  proof_iff.symm.trans (hom_nonempty_iff _ _)

end
end CryptoLogic.Presented
